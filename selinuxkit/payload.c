#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

static void append_log(const char *msg) {
    int fd = open("/data/local/tmp/kernel_payload.log", O_WRONLY | O_CREAT | O_APPEND, 0644);
    if (fd >= 0) {
        (void)!write(fd, msg, strlen(msg));
        close(fd);
    }
}

static void read_ctx(char *out, size_t outsz) {
    int fd = open("/proc/self/attr/current", O_RDONLY);
    if (fd < 0) {
        snprintf(out, outsz, "open_errno=%d", errno);
        return;
    }
    ssize_t n = read(fd, out, outsz - 1);
    if (n < 0) n = 0;
    out[n] = 0;
    for (ssize_t i = 0; i < n; i++) {
        if (out[i] == '\n' || out[i] == '\r') out[i] = 0;
    }
    close(fd);
}

int main(void) {
    char buf[512];
    char ctx[256];
    read_ctx(ctx, sizeof(ctx));
    snprintf(buf, sizeof(buf), "kernel_payload: uid=%d euid=%d ctx=[%s]\n", (int)getuid(), (int)geteuid(), ctx);
    append_log(buf);

    int fd = open("/sys/fs/selinux/enforce", O_WRONLY);
    if (fd < 0) {
        snprintf(buf, sizeof(buf), "kernel_payload: open enforce failed errno=%d (%s)\n", errno, strerror(errno));
        append_log(buf);
    } else {
        ssize_t w = write(fd, "0", 1);
        snprintf(buf, sizeof(buf), "kernel_payload: write enforce 0 -> %zd errno=%d (%s)\n", w, errno, strerror(errno));
        append_log(buf);
        close(fd);
    }

    fd = open("/sys/fs/selinux/enforce", O_RDONLY);
    if (fd >= 0) {
        char v[16];
        ssize_t n = read(fd, v, sizeof(v) - 1);
        if (n < 0) n = 0;
        v[n] = 0;
        snprintf(buf, sizeof(buf), "kernel_payload: enforce now=[%s]\n", v);
        append_log(buf);
        close(fd);
    }
    return 0;
}
