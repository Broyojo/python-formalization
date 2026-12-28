"""Cases of Lib/email on actual values, see corelibs_values.py"""

from email.mime import audio, image

MARKS = [b"FORM", b"AIFF", b"AIFC", b".snd", b"RIFF", b"WAVE", b"fmt ", b"WEBP", b"JFIF", b"Exif", b"\xff\xd8\xff\xdb", b"\x89PNG\r\n\x1a\n", b"GIF87a", b"GIF89a", b"MM", b"II", b"\x01\xda", b"P1\n", b"P4 ", b"P2\t", b"P5\r", b"P3\n", b"P6 ", b"P1", b"\x59\xa6\x6a\x95", b"#define ", b"BM", b"\x76\x2f\x31\x01"]
WHOLE = [b"FORM\0\0\0\x01AIFF", b"FORM\0\0\0\x01AIFC", b"RIFF\0\0\0\x01WAVEfmt ", b"RIFF\0\0\0\x01WEBP", b"\xff\xd8\xff\xe0\0\x10JFIF", b"\xff\xd8\xff\xe1\0\x10Exif"]


def data(marks):
    def gen(rng):
        junk = lambda n: bytes(rng.choice(b"\0\x01 PIMFO\n16\xff") for _ in range(n))
        k = rng.random()
        if k < .4:
            t = rng.choice(marks) + junk(rng.randrange(4))
        elif k < .7:
            t = junk(rng.choice([0, 0, 4, 6, 8, rng.randrange(10)])) + rng.choice(marks) + junk(rng.randrange(4)) + rng.choice(MARKS)
        else:
            t = rng.choice(MARKS + WHOLE) + junk(rng.choice([0, 4, rng.randrange(6)])) + rng.choice(MARKS)
        if rng.random() < .3:
            i = rng.randrange(len(t) + 1)
            t = t[:i] + rng.choice([b"", junk(1)]) + t[i + 1:]
        return (t,)
    return gen


OF = {"_aiff": WHOLE[:2], "_au": [b".snd"], "_wav": WHOLE[2:3], "_jpeg": WHOLE[4:] + [b"\xff\xd8\xff\xdb"], "_png": [MARKS[11]], "_gif": MARKS[12:14], "_tiff": MARKS[14:16], "_rgb": [b"\x01\xda"], "_pbm": [b"P1\n", b"P4 ", b"P1\r"], "_pgm": [b"P2\t", b"P5\r", b"P2 "], "_ppm": [b"P3\n", b"P6 "],
      "_rast": [MARKS[24]], "_xbm": [b"#define "], "_bmp": [b"BM"], "_webp": WHOLE[3:4], "_exr": [MARKS[27]]}
FNS = {n: (data(m), getattr(audio if n in ("_aiff", "_au", "_wav") else image, n)) for n, m in OF.items()}
