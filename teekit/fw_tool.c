#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

typedef int (*load2mem_mask_fn)(const void *in, uint32_t len, void *out,
                                uint32_t *out_len, uint32_t heap_mask);
typedef void *(*ion_create_mask_fn)(uint32_t len, uint32_t alignment, uint32_t heap_mask);
typedef void (*ion_release_fn)(void *ion);
typedef int (*verify_init_fn)(const char *name, const char *out_path);
typedef int (*verify_update_fn)(uint32_t fd, void *buf, int32_t *len, uint32_t chunk_id,
                                const char *out_path, int mode);
typedef int (*verify_final_fn)(void);

static unsigned char *read_file(const char *path, size_t *size_out) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) { perror(path); return NULL; }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size <= 0) { perror("fstat"); close(fd); return NULL; }
    size_t n = (size_t)st.st_size;
    unsigned char *buf = malloc(n);
    if (!buf) { close(fd); return NULL; }
    size_t done = 0;
    while (done < n) {
        ssize_t r = read(fd, buf + done, n - done);
        if (r <= 0) { perror("read"); free(buf); close(fd); return NULL; }
        done += (size_t)r;
    }
    close(fd);
    *size_out = n;
    return buf;
}

static int write_file(const char *path, const void *buf, size_t n) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) { perror(path); return -1; }
    size_t done = 0;
    while (done < n) {
        ssize_t r = write(fd, (const unsigned char *)buf + done, n - done);
        if (r <= 0) { perror("write"); close(fd); return -1; }
        done += (size_t)r;
    }
    close(fd);
    return 0;
}

static uint32_t sum32_le(const unsigned char *p, size_t n) {
    uint32_t s = 0;
    size_t i = 0;
    for (; i + 4 <= n; i += 4) { uint32_t v; memcpy(&v, p + i, 4); s += v; }
    if (i < n) { uint32_t v = 0; memcpy(&v, p + i, n - i); s += v; }
    return s;
}

static uint32_t rd32(const unsigned char *p) { uint32_t v; memcpy(&v, p, 4); return v; }

struct ion_obj_view {
    uint32_t ion_fd;
    uint32_t handle;
    uint32_t shared_fd;
    uint32_t map_len;
    void *mapped;
    uint32_t requested;
};

static int cmd_manual(int argc, char **argv) {
    if (argc < 10) {
        fprintf(stderr,
                "usage: %s manual NAME INPUT OUTPUT LEN2 CHUNK2 LEN1 CHUNK1 MODE2 MODE1 [OFF2 OFF1]\n",
                argv[0]);
        return 2;
    }
    const char *name = argv[2];
    size_t n = 0;
    unsigned char *in = read_file(argv[3], &n);
    if (!in) return 1;
    uint32_t len2 = (uint32_t)strtoul(argv[5], NULL, 0);
    uint32_t chunk2 = (uint32_t)strtoul(argv[6], NULL, 0);
    uint32_t len1 = (uint32_t)strtoul(argv[7], NULL, 0);
    uint32_t chunk1 = (uint32_t)strtoul(argv[8], NULL, 0);
    int mode2 = (int)strtol(argv[9], NULL, 0);
    int mode1 = argc > 10 ? (int)strtol(argv[10], NULL, 0) : 0;
    uint64_t off2 = argc > 11 ? strtoull(argv[11], NULL, 0) : 0;
    uint64_t off1 = argc > 12 ? strtoull(argv[12], NULL, 0) : 0;
    if ((uint64_t)len2 + off2 > n || (len1 && (uint64_t)len1 + off1 > n)) {
        fprintf(stderr, "invalid lengths/offsets (file=%zu)\n", n);
        return 2;
    }
    void *hu = dlopen("libfw_util.so", RTLD_NOW | RTLD_GLOBAL);
    void *hc = dlopen("libfw_util_ca.so", RTLD_NOW | RTLD_GLOBAL);
    if (!hu || !hc) { fprintf(stderr, "dlopen: %s\n", dlerror()); return 1; }
    ion_create_mask_fn ion_create_mask = (ion_create_mask_fn)dlsym(hu, "ion_create_with_heap_mask");
    ion_release_fn ion_rel = (ion_release_fn)dlsym(hu, "ion_release");
    verify_init_fn v_init = (verify_init_fn)dlsym(hc, "fw_util_verify_init");
    verify_update_fn v_update = (verify_update_fn)dlsym(hc, "fw_util_verify_update");
    verify_final_fn v_final = (verify_final_fn)dlsym(hc, "fw_util_verify_final");
    if (!ion_create_mask || !ion_rel || !v_init || !v_update || !v_final) {
        fprintf(stderr, "dlsym failed: %s\n", dlerror());
        return 1;
    }
    fprintf(stderr, "[manual] name=%s input=%s len=%zu\n", name, argv[3], n);
    int rc = v_init(name, NULL);
    fprintf(stderr, "[manual] init(%s,NULL) rc=%d (0x%08x)\n", name, rc, (uint32_t)rc);
    if (rc != 0) return 1;
    uint32_t cap = len2 > len1 ? len2 : len1;
    void *ion = ion_create_mask(cap, 0x10, 4);
    if (!ion) { fprintf(stderr, "ion_create failed cap=%u\n", cap); return 1; }
    struct ion_obj_view *v = (struct ion_obj_view *)ion;
    int32_t out_l = 0;
    if (mode2 && len2) {
        memset(v->mapped, 0, len2);
        memcpy(v->mapped, in + off2, len2);
        int32_t l = (int32_t)len2;
        fprintf(stderr, "[manual] stage2 fd=%u mapped=%p off=%llu len=%d chunk=0x%08x mode=%d\n",
                v->shared_fd, v->mapped, (unsigned long long)off2, l, chunk2, mode2);
        rc = v_update(v->shared_fd, v->mapped, &l, chunk2, NULL, mode2);
        fprintf(stderr, "[manual] stage2 rc=%d (0x%08x) len_after=%d sum32=0x%08x\n", rc,
                (uint32_t)rc, l, sum32_le((unsigned char *)v->mapped,
                                          (uint32_t)l <= len2 ? (uint32_t)l : len2));
        char path[1024];
        snprintf(path, sizeof(path), "%s.stage2.bin", argv[4]);
        write_file(path, v->mapped, len2);
    }
    uint32_t total_out = 0;
    uint32_t consumed_in = 0;
    unsigned char *accum = NULL;
    int repeat = 1;
    const char *re = getenv("FW_REPEAT");
    if (re) repeat = atoi(re);
    uint32_t sched[256];
    int nsched = 0;
    const char *se = getenv("FW_CHUNK_SCHED");
    if (se) {
        char *copy = strdup(se);
        char *save = NULL;
        for (char *tok = strtok_r(copy, ",", &save); tok && nsched < 256;
             tok = strtok_r(NULL, ",", &save)) {
            sched[nsched++] = (uint32_t)strtoul(tok, NULL, 0);
        }
        free(copy);
        repeat = nsched;
    }
    if (repeat < 1) repeat = 1;
    const char *dumpmem = getenv("FW_DUMPMEM");
    if (rc == 0 && mode1 && len1) {
        memset(v->mapped, 0, cap);
        memcpy(v->mapped, in + off1, len1);
        accum = malloc(len1 + 0x10000);
        for (int it = 0; it < repeat; it++) {
            int32_t l;
            uint32_t this_chunk = chunk1;
            if (nsched) {
                uint32_t in_len = sched[it];
                if (in_len > cap || (uint64_t)consumed_in + in_len > len1) {
                    fprintf(stderr, "[manual] invalid schedule at %d len=%u\n", it, in_len);
                    rc = -22;
                    break;
                }
                memset(v->mapped, 0, cap);
                memcpy(v->mapped, in + off1 + consumed_in, in_len);
                l = (int32_t)in_len;
            } else if (it == 0) {
                l = (int32_t)len1;
            } else {
                const char *lm = getenv("FW_LENMODE");
                if (lm && !strcmp(lm, "orig")) l = (int32_t)len1;
                else if (lm && !strcmp(lm, "prev")) l = out_l;
                else l = (int32_t)(len1 - total_out);
                const char *rm = getenv("FW_RELOADMODE");
                if (rm && !strcmp(rm, "same")) {
                    memset(v->mapped, 0, cap);
                    memcpy(v->mapped, in + off1, len1);
                } else if (rm && !strcmp(rm, "remain")) {
                    memset(v->mapped, 0, cap);
                    memcpy(v->mapped, in + off1 + total_out, len1 - total_out);
                }
                const char *nc = getenv("FW_NEXT_CHUNK");
                if (nc) this_chunk = (uint32_t)strtoul(nc, NULL, 0);
                /* keep: leave the previous in-place result untouched */
            }
            fprintf(stderr, "[manual] stage1[%d] fd=%u mapped=%p off=%llu len=%d chunk=0x%08x mode=%d\n",
                    it, v->shared_fd, v->mapped, (unsigned long long)off1, l, this_chunk, mode1);
            rc = v_update(v->shared_fd, v->mapped, &l, this_chunk, NULL, mode1);
            size_t view = (l > 0 && (uint32_t)l <= cap) ? (uint32_t)l : cap;
            fprintf(stderr, "[manual] stage1[%d] rc=%d (0x%08x) len_after=%d sum32_head=0x%08x sum32_all=0x%08x\n",
                    it, rc, (uint32_t)rc, l, sum32_le((unsigned char *)v->mapped, view),
                    sum32_le((unsigned char *)v->mapped, cap));
            if (dumpmem) {
                char dp[1024];
                snprintf(dp, sizeof(dp), "%s.mem%d.bin", argv[4], it);
                write_file(dp, v->mapped, cap);
            }
            if (rc != 0 || l <= 0) break;
            if (nsched) consumed_in += sched[it];
            out_l = l;
            if ((uint64_t)total_out + (uint32_t)l <= len1 + 0x10000) {
                memcpy(accum + total_out, v->mapped, (uint32_t)l);
                total_out += (uint32_t)l;
            }
        }
        out_l = (int32_t)total_out;
    }
    int wrote = 0;
    if (rc == 0 && mode1 && len1 && out_l >= 0 && (uint32_t)out_l <= len1 + 0x10000) {
        write_file(argv[4], accum ? accum : v->mapped, (uint32_t)out_l);
        fprintf(stderr, "[manual] wrote %d bytes to %s\n", out_l, argv[4]);
        wrote = 1;
    }
    free(accum);
    ion_rel(ion);
    int fr = v_final();
    fprintf(stderr, "[manual] final rc=%d (0x%08x)\n", fr, (uint32_t)fr);
    return rc == 0 && fr == 0 && (!mode1 || len1 == 0 || wrote) ? 0 : 1;
}

static int cmd_load2mem(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s load2mem INPUT OUTPUT [MASK]\n", argv[0]); return 2; }
    size_t n = 0;
    unsigned char *in = read_file(argv[2], &n);
    if (!in) return 1;
    unsigned char *out = calloc(1, n + 0x10000);
    if (!out) return 1;
    uint32_t out_len = (uint32_t)n;
    uint32_t mask = argc >= 5 ? (uint32_t)strtoul(argv[4], NULL, 0) : 4;
    void *h = dlopen("libfw_util.so", RTLD_NOW | RTLD_GLOBAL);
    if (!h) { fprintf(stderr, "dlopen libfw_util.so: %s\n", dlerror()); return 1; }
    load2mem_mask_fn fn = (load2mem_mask_fn)dlsym(h, "plt_fw_verify_load2mem_with_heap_mask");
    if (!fn) { fprintf(stderr, "dlsym: %s\n", dlerror()); return 1; }
    fprintf(stderr, "[tool] input=%s len=%zu mask=%u out_cap=%zu\n", argv[2], n, mask, n + 0x10000);
    int rc = fn(in, (uint32_t)n, out, &out_len, mask);
    fprintf(stderr, "[tool] load2mem rc=%d (0x%08x) out_len=%u sum32=0x%08x\n", rc, (uint32_t)rc, out_len,
            out_len <= n + 0x10000 ? sum32_le(out, out_len) : 0);
    if (rc == 0) {
        size_t prefix = n < 64 ? n : 64;
        fprintf(stderr, "[tool] input head: ");
        for (size_t i = 0; i < prefix; i++) fprintf(stderr, "%02x", in[i]);
        fprintf(stderr, "\n[tool] output head: ");
        for (size_t i = 0; i < prefix && i < out_len; i++) fprintf(stderr, "%02x", out[i]);
        fprintf(stderr, "\n");
        write_file(argv[3], out, out_len);
    }
    free(out); free(in);
    return rc == 0 ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s load2mem INPUT OUTPUT [MASK]\n", argv[0]);
        return 2;
    }
    if (!strcmp(argv[1], "load2mem")) return cmd_load2mem(argc, argv);
    if (!strcmp(argv[1], "manual")) return cmd_manual(argc, argv);
    fprintf(stderr, "unknown command: %s\n", argv[1]);
    return 2;
}
