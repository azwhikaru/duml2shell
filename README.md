## DJI DUML2Shell

Get Rooted ADB Shell on a DJI E3 Device, SELinux permissive

## Vulnerability scope

Tested on

|     Model      |   Start    |    End     |
| :------------: | :--------: | :--------: |
| DJI Mini 5 Pro | 01.00.0700 |            |
|   DJI Neo 2    | 01.00.0700 | 01.00.0900 |
|   DJI Lito 1   |            |            |
|  DJI Lito X1   |            |            |

Welcome you to share your test results, open PR

## Usage

You may need the correct versions of pyusb and libusb. Let your agent take care of that for you

- teekit

  Use TA to dump an E3 platform image, such as bootarea

- selinuxkit

  Bypass SELinux

- rootkit

  Access the ADB shell via TCP/IP. You'll need to configure RNDIS NIC to 192.168.42.3 first

- duml2shell

  It's basically a rootkit + selinuxkit. Access ADB via USB is optional

## Some good stuff

- [DJI Firmware DB](https://djidb.pages.dev/#/products)

- [Want to know about DJI chips?](https://azwhikaru.com/posts/dji-s-mysterious-chips/)