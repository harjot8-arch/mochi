/* Self-check for Mochi's rasterizer: a diagonal stroke must only touch pixels near the segment.
 * Run: D:\tcc\i386-win32-tcc.exe -run -luser32 -lgdi32 -ladvapi32 test_raster.c
 * (64-bit TCC 0.9.27 fails this: it mangles computed float arguments.) */
#define WinMain mochi_winmain
#include "mochi.c"
#undef WinMain
#include <stdio.h>

int main(void) {
    static U32 buf[64 * 64]; int x, y, bad = 0, hit = 0;
    W = H = 64; pix = buf; ident();
    line2(10, 10, 50, 30, 2, OL);
    for (y = 0; y < 64; y++) for (x = 0; x < 64; x++) if (buf[y * 64 + x] >> 24) {
        /* distance from pixel centre to the segment */
        float t = clampf(((x + .5f - 10) * 40 + (y + .5f - 10) * 20) / 2000.f, 0, 1);
        float dx = x + .5f - (10 + 40 * t), dy = y + .5f - (10 + 20 * t);
        hit++; if (dx * dx + dy * dy > 4) { bad++; if (bad < 5) printf("stray pixel %d,%d\n", x, y); }
    }
    printf("hit=%d bad=%d\n", hit, bad);
    return !(hit > 40 && bad == 0);
}
