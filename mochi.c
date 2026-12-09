/* Mochi - a tiny chibi cat that lives on your desktop.
 * Plain C + Win32 only (user32/gdi32/kernel32/advapi32). Every shape is drawn by a
 * small built-in anti-aliased rasterizer, so no GDI+, no .NET, no image files.
 * Build: build.cmd (Tiny C Compiler on D:\tcc).
 * Privacy: the keyboard hook only checks for a few shortcuts (Ctrl+C/V/Z/S, PrintScreen,
 * Win+Shift+S, Caps Lock, Backspace). Nothing you type is stored or sent anywhere. */
#define _WIN32_WINNT 0x0601
#define UNICODE
#define _UNICODE
#include <windows.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>

#define CAT_SIZE 0.7f            /* 1.0 = about 95 px tall at 100% display scaling */
#define PI 3.14159265f

typedef unsigned int U32;
#define C(r,g,b) (0xFF000000u|((U32)(r)<<16)|((U32)(g)<<8)|(U32)(b))
#define CA(a,r,g,b) (((U32)(a)<<24)|((U32)(r)<<16)|((U32)(g)<<8)|(U32)(b))
static const U32 OL = C(78,54,50), FUR = C(255,248,240), PATCH = C(248,178,112), PINK = C(255,172,188),
    EYE = C(44,32,48), WHITE = C(255,255,255), BLUSH = CA(130,255,130,160), IRIS = CA(120,150,110,200),
    MOUTH = C(205,84,108), GOLD = C(255,212,74), TEAR = CA(170,150,205,255), BOW = C(255,120,160),
    COLLAR = C(255,92,124), STRIPE = C(232,146,84), WHISK = CA(150,78,54,50), HATCH = CA(150,235,110,140);

/* missing from TCC headers */
typedef struct { DWORD cb, faults; SIZE_T peakWs, ws, a, b, c, d, e, f; } PMC;
BOOL WINAPI K32GetProcessMemoryInfo(HANDLE, PMC *, DWORD);
BOOL WINAPI GetSystemTimes(FILETIME *, FILETIME *, FILETIME *);
BOOL WINAPI SetProcessDPIAware(void);
typedef struct { POINT pt; DWORD data, flags, time; ULONG_PTR extra; } MLL;
typedef struct { DWORD vk, scan, flags, time; ULONG_PTR extra; } KLL;

/* ===================== tiny vector rasterizer ===================== */
static float SC; static int W, H; static U32 *pix; static HDC memdc; static HWND hwnd;
static float galpha = 1;
typedef struct { float a, b, c, d, e, f; } M;
static M mat, mst[16]; static int msp;
static void push(void) { mst[msp++] = mat; }
static void pop(void) { mat = mst[--msp]; }
static void ident(void) { mat.a = mat.d = 1; mat.b = mat.c = mat.e = mat.f = 0; }
static void translate(float x, float y) { mat.e += mat.a * x + mat.c * y; mat.f += mat.b * x + mat.d * y; }
static void scale(float sx, float sy) { mat.a *= sx; mat.b *= sx; mat.c *= sy; mat.d *= sy; }
static void rotate(float deg) {
    float r = deg * PI / 180, cs = (float)cos(r), sn = (float)sin(r); M m = mat;
    mat.a = m.a * cs + m.c * sn; mat.b = m.b * cs + m.d * sn; mat.c = -m.a * sn + m.c * cs; mat.d = -m.b * sn + m.d * cs;
}
static float clampf(float v, float a, float b) { return v < a ? a : v > b ? b : v; }
static float minf(float a, float b) { return a < b ? a : b; }
static float maxf(float a, float b) { return a > b ? a : b; }

static void blend(U32 *p, U32 c, float cov) {
    float a = (c >> 24) / 255.f * cov * galpha, ia; U32 d;
    if (a < 0.004f) return;
    d = *p; ia = 1 - a;
    *p = ((U32)(255 * a + (d >> 24) * ia + .5f) << 24) | ((U32)(((c >> 16) & 255) * a + ((d >> 16) & 255) * ia + .5f) << 16)
       | ((U32)(((c >> 8) & 255) * a + ((d >> 8) & 255) * ia + .5f) << 8) | (U32)((c & 255) * a + (d & 255) * ia + .5f);
}

typedef float (*Sdf)(float, float, const float *);
/* fill + centred outline of any signed-distance shape, inside a local-space bounding box */
static void shape(Sdf f, const float *u, float x0, float y0, float x1, float y1, U32 fill, U32 line, float lw) {
    float det = mat.a * mat.d - mat.b * mat.c, s = (float)sqrt(fabs(det)), pad, mnx = 1e9f, mny = 1e9f, mxx = -1e9f, mxy = -1e9f;
    float xs[4], ys[4], ia, ib, ic, id, hw; int i, X, Y, ix0, ix1, iy0, iy1, hasFill = (fill >> 24) != 0, hasLine = lw > 0 && (line >> 24);
    if (s < 1e-4f) return;
    pad = lw * .5f + 2 / s; x0 -= pad; y0 -= pad; x1 += pad; y1 += pad;
    xs[0] = x0; ys[0] = y0; xs[1] = x1; ys[1] = y0; xs[2] = x0; ys[2] = y1; xs[3] = x1; ys[3] = y1;
    for (i = 0; i < 4; i++) {
        float px = mat.a * xs[i] + mat.c * ys[i] + mat.e, py = mat.b * xs[i] + mat.d * ys[i] + mat.f;
        mnx = minf(mnx, px); mxx = maxf(mxx, px); mny = minf(mny, py); mxy = maxf(mxy, py);
    }
    ix0 = mnx < 0 ? 0 : (int)mnx; iy0 = mny < 0 ? 0 : (int)mny;
    ix1 = mxx > W - 1 ? W - 1 : (int)mxx + 1; iy1 = mxy > H - 1 ? H - 1 : (int)mxy + 1;
    ia = mat.d / det; ib = -mat.b / det; ic = -mat.c / det; id = mat.a / det; hw = lw * s * .5f;
    for (Y = iy0; Y <= iy1; Y++) for (X = ix0; X <= ix1; X++) {
        float px = X + .5f - mat.e, py = Y + .5f - mat.f, d = f(ia * px + ic * py, ib * px + id * py, u) * s;
        U32 *p = pix + Y * W + X;
        if (hasFill && d < .5f) blend(p, fill, clampf(.5f - d, 0, 1));
        if (hasLine) { float o = hw + .5f - (float)fabs(d); if (o > 0) blend(p, line, minf(o, 1)); }
    }
}

static float sd_ell(float x, float y, const float *u) {
    float px = x - u[0], py = y - u[1], rx = u[2], ry = u[3];
    float k0 = (float)sqrt((px / rx) * (px / rx) + (py / ry) * (py / ry));
    float k1 = (float)sqrt((px / (rx * rx)) * (px / (rx * rx)) + (py / (ry * ry)) * (py / (ry * ry)));
    return k1 < 1e-6f ? -minf(rx, ry) : k0 * (k0 - 1) / k1;
}
static float sd_poly(float px, float py, const float *u) {
    int n = (int)u[0], i, j; const float *v = u + 1; float d = (px - v[0]) * (px - v[0]) + (py - v[1]) * (py - v[1]), s = 1;
    for (i = 0, j = n - 1; i < n; j = i, i++) {
        float ex = v[2*j] - v[2*i], ey = v[2*j+1] - v[2*i+1], wx = px - v[2*i], wy = py - v[2*i+1];
        float t = clampf((wx * ex + wy * ey) / (ex * ex + ey * ey + 1e-9f), 0, 1), bx = wx - ex * t, by = wy - ey * t;
        int c1 = py >= v[2*i+1], c2 = py < v[2*j+1], c3 = ex * wy > ey * wx;
        d = minf(d, bx * bx + by * by);
        if ((c1 && c2 && c3) || (!c1 && !c2 && !c3)) s = -s;
    }
    return s * (float)sqrt(d);
}
static float sd_caps(float px, float py, const float *u) {   /* thick polyline */
    int n = (int)u[0], i; const float *v = u + 2; float best = (px - v[0]) * (px - v[0]) + (py - v[1]) * (py - v[1]);
    for (i = 0; i < n - 1; i++) {
        float ex = v[2*i+2] - v[2*i], ey = v[2*i+3] - v[2*i+1], wx = px - v[2*i], wy = py - v[2*i+1];
        float t = clampf((wx * ex + wy * ey) / (ex * ex + ey * ey + 1e-9f), 0, 1), bx = wx - ex * t, by = wy - ey * t;
        best = minf(best, bx * bx + by * by);
    }
    return (float)sqrt(best) - u[1];
}
static float sd_rbox(float x, float y, const float *u) {
    float qx = (float)fabs(x - u[0]) - u[2] + u[4], qy = (float)fabs(y - u[1]) - u[3] + u[4], mx = maxf(qx, 0), my = maxf(qy, 0);
    return (float)sqrt(mx * mx + my * my) + minf(maxf(qx, qy), 0) - u[4];
}
static float sd_heart(float x, float y, const float *u) {
    float s = u[2], px = (float)fabs(x - u[0]) / s, py = -(y - u[1]) / s + .5f, a, b, m;
    if (py + px > 1) return ((float)sqrt((px - .25f) * (px - .25f) + (py - .75f) * (py - .75f)) - .35355f) * s;
    a = px * px + (py - 1) * (py - 1); m = .5f * maxf(px + py, 0); b = (px - m) * (px - m) + (py - m) * (py - m);
    return (float)sqrt(minf(a, b)) * (px - py > 0 ? 1 : -1) * s;
}

static float ub[2 + 2 * 48];
static void ell(float cx, float cy, float w, float h, U32 fill, U32 line, float lw) {
    float u[4]; u[0] = cx; u[1] = cy; u[2] = w * .5f; u[3] = h * .5f;
    shape(sd_ell, u, cx - w * .5f, cy - h * .5f, cx + w * .5f, cy + h * .5f, fill, line, lw);
}
static void ell_tl(float x, float y, float w, float h, U32 fill, U32 line, float lw) { ell(x + w / 2, y + h / 2, w, h, fill, line, lw); }
static void blob(U32 fill, float cx, float cy, float w, float h) { ell(cx, cy, w, h, fill, OL, 2.6f); }
static void bbox(const float *p, int n, float *b) {
    int i; b[0] = b[2] = p[0]; b[1] = b[3] = p[1];
    for (i = 1; i < n; i++) { b[0] = minf(b[0], p[2*i]); b[2] = maxf(b[2], p[2*i]); b[1] = minf(b[1], p[2*i+1]); b[3] = maxf(b[3], p[2*i+1]); }
}
static void poly(const float *p, int n, U32 fill, U32 line, float lw) {
    float b[4]; ub[0] = (float)n; memcpy(ub + 1, p, n * 2 * sizeof(float)); bbox(p, n, b);
    shape(sd_poly, ub, b[0], b[1], b[2], b[3], fill, line, lw);
}
static void strokep(const float *p, int n, float w, U32 col) {
    float b[4]; ub[0] = (float)n; ub[1] = w * .5f; memcpy(ub + 2, p, n * 2 * sizeof(float)); bbox(p, n, b);
    shape(sd_caps, ub, b[0] - w, b[1] - w, b[2] + w, b[3] + w, col, 0, 0);
}
static void line2(float x0, float y0, float x1, float y1, float w, U32 col) { float p[4]; p[0] = x0; p[1] = y0; p[2] = x1; p[3] = y1; strokep(p, 2, w, col); }
static void lines3(float a, float b, float c, float d, float e, float f, float w, U32 col) {
    float p[6]; p[0] = a; p[1] = b; p[2] = c; p[3] = d; p[4] = e; p[5] = f; strokep(p, 3, w, col);
}
/* GDI+-style arc: bounding rect + start/sweep in degrees, clockwise on screen */
static void arc(float x, float y, float w, float h, float start, float sweep, float lw, U32 col) {
    float p[24]; int i;
    for (i = 0; i < 12; i++) { float a = (start + sweep * i / 11) * PI / 180; p[2*i] = x + w / 2 + w / 2 * (float)cos(a); p[2*i+1] = y + h / 2 + h / 2 * (float)sin(a); }
    strokep(p, 12, lw, col);
}
static void bez(const float *c, float w, U32 col) {
    float p[32]; int i;
    for (i = 0; i < 16; i++) {
        float t = i / 15.f, s = 1 - t, a = s * s * s, b = 3 * s * s * t, d = 3 * s * t * t, e = t * t * t;
        p[2*i] = a * c[0] + b * c[2] + d * c[4] + e * c[6]; p[2*i+1] = a * c[1] + b * c[3] + d * c[5] + e * c[7];
    }
    strokep(p, 16, w, col);
}
static void rectf(float x, float y, float w, float h, U32 fill, U32 line, float lw) {
    float p[8]; p[0] = x; p[1] = y; p[2] = x + w; p[3] = y; p[4] = x + w; p[5] = y + h; p[6] = x; p[7] = y + h; poly(p, 4, fill, line, lw);
}
static void star(float cx, float cy, float r, U32 col) {
    float q = r * .28f, p[16];
    p[0] = cx; p[1] = cy - r; p[2] = cx + q; p[3] = cy - q; p[4] = cx + r; p[5] = cy; p[6] = cx + q; p[7] = cy + q;
    p[8] = cx; p[9] = cy + r; p[10] = cx - q; p[11] = cy + q; p[12] = cx - r; p[13] = cy; p[14] = cx - q; p[15] = cy - q;
    poly(p, 8, col, 0, 0);
}
static void heart(float cx, float cy, float s, U32 fill) {
    float u[3]; u[0] = cx; u[1] = cy; u[2] = s;
    shape(sd_heart, u, cx - s, cy - s, cx + s, cy + s, fill, OL, 1.1f);
}

/* ---- text: GDI renders glyph coverage once, cached ---- */
typedef struct { WCHAR s[48]; int px, w, h; unsigned char *cov; } Glyph;
static Glyph gcache[16]; static int gnext;
static Glyph *glyph(const WCHAR *s, int px) {
    int i, len; Glyph *g; HDC dc; HFONT f; HGDIOBJ of, ob; SIZE sz; BITMAPINFO bi; void *bits; HBITMAP bm;
    for (i = 0; i < 16; i++) if (gcache[i].cov && gcache[i].px == px && !wcscmp(gcache[i].s, s)) return &gcache[i];
    g = &gcache[gnext++ % 16]; free(g->cov); g->cov = 0;
    wcsncpy(g->s, s, 47); g->s[47] = 0; g->px = px; len = (int)wcslen(g->s);
    dc = CreateCompatibleDC(0);
    f = CreateFontW(-px, 0, 0, 0, FW_BOLD, 0, 0, 0, DEFAULT_CHARSET, 0, 0, ANTIALIASED_QUALITY, 0, L"Segoe UI");
    of = SelectObject(dc, f); GetTextExtentPoint32W(dc, g->s, len, &sz);
    g->w = sz.cx + 2; g->h = sz.cy;
    memset(&bi, 0, sizeof bi); bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER); bi.bmiHeader.biWidth = g->w;
    bi.bmiHeader.biHeight = -g->h; bi.bmiHeader.biPlanes = 1; bi.bmiHeader.biBitCount = 32;
    bm = CreateDIBSection(dc, &bi, DIB_RGB_COLORS, &bits, 0, 0); ob = SelectObject(dc, bm);
    memset(bits, 0, g->w * g->h * 4); SetBkMode(dc, TRANSPARENT); SetTextColor(dc, RGB(255, 255, 255));
    TextOutW(dc, 1, 0, g->s, len); GdiFlush();
    g->cov = (unsigned char *)malloc(g->w * g->h);
    for (i = 0; i < g->w * g->h; i++) g->cov[i] = (unsigned char)((((U32 *)bits)[i] >> 16) & 255);
    SelectObject(dc, ob); SelectObject(dc, of); DeleteObject(bm); DeleteObject(f); DeleteDC(dc);
    return g;
}
static void glyph_draw(Glyph *g, int X, int Y, U32 col) {
    int x, y;
    for (y = 0; y < g->h; y++) for (x = 0; x < g->w; x++) {
        int c = g->cov[y * g->w + x], px = X + x, py = Y + y;
        if (c && px >= 0 && py >= 0 && px < W && py < H) blend(pix + py * W + px, col, c / 255.f);
    }
}
static void text_at(const WCHAR *s, float lx, float ly, int px, U32 fill, int outline) {
    Glyph *g = glyph(s, px); int dx, dy;
    int x0 = (int)(mat.a * lx + mat.c * ly + mat.e - g->w / 2), y0 = (int)(mat.b * lx + mat.d * ly + mat.f - g->h / 2);
    if (outline) for (dy = -2; dy <= 2; dy++) for (dx = -2; dx <= 2; dx++) if ((dx || dy) && dx * dx + dy * dy <= 5) glyph_draw(g, x0 + dx, y0 + dy, OL);
    glyph_draw(g, x0, y0, fill);
}

/* ===================== cat state ===================== */
enum { SIT, WALK, SLEEP, CROUCH, JUMP, LAND, DANGLE, GROOM, EAT, TYPE, SPIN, STRETCH, DIZZY,
       BOX, YARN, BUTTERFLY, FAN, DRINK, DANCE, PEACE };
enum { E_OPEN, E_BLINK, E_SLEEP, E_HAPPY, E_WIDE, E_DIZZY, E_FOCUS, E_SPARKLE, E_HUNT, E_TEARY, E_XX, E_WINK, E_CROSS };
enum { M_W, M_O, M_TONGUE };

static float catX, catY, t, stT, lastT; static int face = 1, st = SIT, running, held, pawFlip, night;
static LARGE_INTEGER qf, q0;
static int eyes = E_OPEN, dangleEye = E_WIDE; static float eyesUntil, blinkAt = 3;
static WCHAR bubble[64]; static float bubbleStart, bubbleUntil;
static float hopT = -9, earTwitch, tilt, tiltTarget, tiltUntil, purrUntil, lookX, lookY, wheelLook;
static float aloofUntil, nextIdle = 9, cursorIdle, path, netX, netY, zT, crumbT, sweatT, lastKey = -9;
static float sleepClickT, petT, lastDel = -9, folderPoll, trimT = 3, secT, cpuT, minT, hotT, lastHot = -999, shortT = -9, rubT, rubSay = -9;
static int food, keys, sleepClicks, pets, backs, capsOn, lastHour = -1, activeMin;
static float foodLeft, yarnX, yarnV, yarnRot, batT, bfX, bfY, danceT;
static POINT lastCur, heldAt; static float jfX, jfY, jtX, jtY;
static WCHAR lastFolder[260], gdel[64];
static ULONGLONG cpuIdle0, cpuTot0;
static UINT curInterval;

typedef struct { float x, y, vx, vy, life, max, size; int kind; WCHAR txt[4]; } P;
static P ps[64]; static int np;

static unsigned rs = 2463534242u;
static unsigned xr(void) { rs ^= rs << 13; rs ^= rs >> 17; rs ^= rs << 5; return rs; }
static float R(float a, float b) { return a + (xr() % 10000) / 10000.f * (b - a); }
static int RI(int n) { return (int)(xr() % (unsigned)n); }
static const WCHAR *pick(const WCHAR *first, ...) {
    va_list ap; const WCHAR *a[16]; int n = 0; const WCHAR *s;
    a[n++] = first; va_start(ap, first);
    while (n < 16 && (s = va_arg(ap, const WCHAR *)) != 0) a[n++] = s;
    va_end(ap); return a[RI(n)];
}
static void Go(int s) { st = s; stT = 0; }
static void Say(const WCHAR *s, float dur) { wcsncpy(bubble, s, 63); bubble[63] = 0; bubbleStart = t; bubbleUntil = t + dur; }
static void Eyes(int m, float dur) { eyes = m; eyesUntil = t + dur; }
static void faceTo(float px) { if (fabs(px - catX) > 4) face = px > catX ? 1 : -1; }
static int isFree(void) { return st == SIT || st == WALK || st == TYPE; }
static void emit(int kind, float x, float y, float vx, float vy, float max, float size, const WCHAR *txt) {
    P *p; if (np >= 64) return; p = &ps[np++]; memset(p, 0, sizeof *p);
    p->kind = kind; p->x = x; p->y = y; p->vx = vx; p->vy = vy; p->max = max; p->size = size;
    if (txt) { wcsncpy(p->txt, txt, 3); p->txt[3] = 0; }
}
static void hearts(int n) { while (n--) emit(0, R(-28, 28), R(-90, -70), R(-15, 15), R(-55, -35), R(1, 1.5f), R(1, 1.6f), 0); }
static void sparkles(int n, float y) { while (n--) emit(2, R(-40, 40), y + R(-20, 20), R(-20, 20), R(-30, -10), .9f, R(5, 9), 0); }

static void trim(void) { SetProcessWorkingSetSize(GetCurrentProcess(), (SIZE_T)-1, (SIZE_T)-1); }
static void shortName(const WCHAR *s, WCHAR *out) {
    const WCHAR *b = s, *q; int n;
    for (q = s; *q; q++) if (*q == L'\\' && q[1]) b = q + 1;
    n = (int)wcslen(b); if (n && b[n - 1] == L'\\') n--;
    if (n == 0) { wcscpy(out, L"that"); return; }
    if (n > 14) { wcsncpy(out, b, 13); out[13] = 0x2026; out[14] = 0; }
    else { wcsncpy(out, b, n); out[n] = 0; }
}

static void pounce(float tx, float ty) {
    float dx = tx - catX, dy = ty - catY, d = (float)sqrt(dx * dx + dy * dy), mx = 280 * SC;
    if (d > mx) { tx = catX + dx / d * mx; ty = catY + dy / d * mx; }
    jtX = tx; jtY = ty; Go(CROUCH);
}
static void startYarn(void) { int s = RI(2) ? 1 : -1; yarnX = 130.f * s; yarnV = -170.f * s; Go(YARN); Say(pick(L"a yarn ball!!", L"*wiggles*", L"mine mine mine", 0), 1.6f); }
static void startButterfly(void) { bfX = -120; bfY = -110; Go(BUTTERFLY); Eyes(E_SPARKLE, 1); Say(pick(L"a butterfly!", L"ooh pretty~", 0), 1.6f); }
static void startBox(void) { Go(BOX); hopT = t; Say(pick(L"if I fits, I sits", L"my box now", L"box!!", 0), 2.2f); }
static void startEat(int f) { food = f; foodLeft = 1; Go(EAT); }

static void idle(void) {
    int r = RI(20);
    if (r < 3) Go(GROOM);
    else if (r < 5) { startEat(0); Say(pick(L"ooh, shiny RAM...", L"snack time~", L"*finds a RAM stick*", 0), 1.6f); }
    else if (r < 6) { Go(SPIN); Say(L"tail!!", 1.4f); }
    else if (r < 7) Go(STRETCH);
    else if (r < 9) { aloofUntil = t + R(5, 11); Say(pick(L"hmph.", L"*ignores you*", L"busy. cat stuff.", 0), 2); }
    else if (r < 12) Say(pick(L"mrrp?", L"nya~", L"meow :3", L"*stares*", L"pet me?", L"hehe", L"i'm baby", L"*blep*", 0), 1.8f);
    else if (r < 14) startYarn();
    else if (r < 16) startButterfly();
    else if (r < 18) startBox();
    else earTwitch = .4f;
}

/* ===================== reactions ===================== */
static void on_click(int px, int py, int right) {
    float dx, dy;
    if (st == SLEEP) {
        earTwitch = .4f; if (t - sleepClickT > 3) sleepClicks = 0; sleepClickT = t;
        if (++sleepClicks >= 3) { Go(STRETCH); Say(L"mrrr... 5 more min", 2); }
        return;
    }
    if (!isFree()) return;
    if (t < aloofUntil) { earTwitch = .4f; return; }
    if (right) { tiltTarget = 14; tiltUntil = t + 1; emit(1, 0, -104, 0, -22, .9f, 20, L"?"); return; }
    faceTo((float)px);
    dx = px - catX; dy = py - (catY - 52 * SC);
    if (st != TYPE && dx * dx + dy * dy < 260 * 260 * SC * SC && RI(3) == 0) pounce((float)px, py + 34 * SC);
    else { hopT = t; emit(1, 0, -104, 0, -22, .8f, 20, L"!"); }
}
static void on_wheel(int delta) {
    if (!isFree()) return;
    tiltTarget = delta > 0 ? -12.f : 12.f; wheelLook = delta > 0 ? -2.f : 2.f; tiltUntil = t + .7f;
    if (RI(12) == 0) Say(pick(L"wheee~", L"scroll scroll", L"*watches*", 0), 1.4f);
}
static void shortcut(int k) {
    if (t - shortT < 2.5f) return; shortT = t;
    if (st == SLEEP) { earTwitch = .4f; return; }
    if (!isFree() && k != 5) return;
    switch (k) {
    case 1: emit(8, 18, -60, 6, -26, 1.6f, 1, 0); Say(pick(L"copied! *holds it*", L"I'll keep it safe", 0), 1.8f); break;
    case 2: emit(8, 0, -120, 0, 60, .9f, 1, 0); sparkles(3, -20); hopT = t; Say(pick(L"*plop* pasted!", L"paste! nya~", 0), 1.6f); break;
    case 3: sparkles(5, -70); Say(pick(L"undo magic~", L"*rewinds time*", 0), 1.6f); break;
    case 4: Eyes(E_HAPPY, 1.5f); sparkles(4, -80); hopT = t; Say(pick(L"saved! good job <3", L"saved~ so proud", 0), 2); break;
    case 5: Go(PEACE); Say(L"cheese!", 1.6f); break;
    case 6: Eyes(E_WIDE, 1.5f); Say(L"WHY ARE WE YELLING", 1.8f); break;
    case 7: Say(pick(L"oopsie? :3", L"typo monster!", 0), 1.6f); break;
    }
}
static void on_key(DWORD vk, int down) {
    int ctrl, win, shift;
    if (vk == VK_SNAPSHOT && !down) { shortcut(5); return; }
    if (!down) return;
    lastKey = t; pawFlip ^= 1; keys++;
    if (vk == VK_BACK) { if (++backs == 10) shortcut(7); } else backs = 0;
    ctrl = GetAsyncKeyState(VK_CONTROL) < 0; shift = GetAsyncKeyState(VK_SHIFT) < 0;
    win = GetAsyncKeyState(VK_LWIN) < 0 || GetAsyncKeyState(VK_RWIN) < 0;
    if (ctrl && !win && !shift) { if (vk == 'C') shortcut(1); else if (vk == 'V') shortcut(2); else if (vk == 'Z') shortcut(3); else if (vk == 'S') shortcut(4); }
    if (win && shift && vk == 'S') shortcut(5);
    if (vk == VK_CAPITAL) { capsOn ^= 1; if (capsOn) shortcut(6); }
    if (st == TYPE) {
        if (keys % 6 == 0) emit(7, R(-16, 16), -30, R(-10, 10), -30, .9f, 1, 0);
        if (keys % 90 == 0) Say(pick(L"so many words!", L"type type type~", L"*helps*", L"you're so smart", 0), 2);
    }
}
static void pet(void) {
    if (st == SLEEP || st == STRETCH) Go(SIT);
    if (t - petT > 4) pets = 0; petT = t;
    Eyes(E_HAPPY, 2); purrUntil = t + 1.6f; hearts(3);
    if (++pets == 6) { hearts(9); Say(L"I LOVE YOU!! <3", 2.5f); }
    else Say(pick(L"purrr~", L"mrrp <3", L"more pets pls", L"hehe~", L"*purrs loudly*", 0), 1.6f);
}
static void dance(void) { Go(DANCE); danceT = 0; Say(pick(L"dance party!", L"*happy wiggle*", 0), 2); }
static void on_delete(void) {
    WCHAR sn[20], buf[64];
    if (t - lastDel < 4 || st == DANGLE) return; lastDel = t;
    if (!isFree()) Go(SIT);
    Eyes(E_TEARY, 3.5f);
    emit(4, R(-10, 10), -60, 0, -28, 3, 1, 0);
    emit(3, -15, -42, -8, 0, .9f, 1, 0); emit(3, 15, -42, 8, 0, .9f, 1, 0);
    shortName(gdel, sn); wsprintfW(buf, L"bye bye %s...", sn);
    Say(RI(2) ? buf : pick(L"nooo ;w;", L"rip little file", L"it's in file heaven now", 0), 3);
}
static void poll_folder(void) {
    WCHAR cls[64], title[260], sn[20], buf[64]; HWND fg = GetForegroundWindow();
    GetClassNameW(fg, cls, 64);
    if (wcscmp(cls, L"CabinetWClass")) return;
    GetWindowTextW(fg, title, 260);
    if (!wcscmp(title, lastFolder)) return;
    wcscpy(lastFolder, title);
    if (st == SLEEP) Go(SIT);
    if (!isFree()) return;
    Eyes(E_SPARKLE, 2); hopT = t; sparkles(4, -80);
    shortName(title, sn); wsprintfW(buf, L"ooh, %s!", sn);
    Say(RI(2) ? buf : pick(L"what's in here?", L"*sniff sniff*", L"new folder smell~", 0), 2.5f);
}

/* once a second: clock, night mode, hourly meow, CPU heat, water reminder */
static void every_second(void) {
    SYSTEMTIME lt; FILETIME fi, fk, fu; WCHAR buf[64];
    GetLocalTime(&lt);
    night = lt.wHour >= 22 || lt.wHour < 6;
    if (lastHour < 0) lastHour = lt.wHour;
    if (lt.wMinute == 0 && lt.wHour != lastHour) {
        lastHour = lt.wHour;
        if (isFree()) { hopT = t; wsprintfW(buf, L"it's %d o'clock! nya~", lt.wHour % 12 ? lt.wHour % 12 : 12); Say(buf, 3); }
    }
    if ((cpuT += 1) >= 2 && GetSystemTimes(&fi, &fk, &fu)) {
        ULONGLONG idle = ((ULONGLONG)fi.dwHighDateTime << 32) | fi.dwLowDateTime;
        ULONGLONG tot = (((ULONGLONG)fk.dwHighDateTime << 32) | fk.dwLowDateTime) + (((ULONGLONG)fu.dwHighDateTime << 32) | fu.dwLowDateTime);
        if (cpuTot0 && tot > cpuTot0) {
            float busy = 1 - (float)(idle - cpuIdle0) / (float)(tot - cpuTot0);
            hotT = busy > .85f ? hotT + cpuT : 0;
            if (hotT >= 6 && t - lastHot > 120 && isFree()) { lastHot = t; Go(FAN); Say(pick(L"so hot... computer working hard!", L"*fans self* phew", 0), 2.5f); }
        }
        cpuIdle0 = idle; cpuTot0 = tot; cpuT = 0;
    }
    if ((minT += 1) >= 60) {
        LASTINPUTINFO li; li.cbSize = sizeof li; minT = 0;
        if (GetLastInputInfo(&li) && GetTickCount() - li.dwTime < 60000) activeMin++;
        if (activeMin >= 50 && isFree()) { activeMin = 0; startEat(2); Go(DRINK); Say(L"time to drink water! <3", 2.5f); }
    }
}

/* ===================== brain ===================== */
static void brain(float dt, POINT c, float mv, int hover) {
    float hy = catY - 52 * SC, dx = c.x - catX, dy = c.y - hy, d = (float)sqrt(dx * dx + dy * dy) + .01f, lx, ly;
    running = 0;
    if (t > tiltUntil) { tiltTarget = 0; wheelLook = 0; }
    tilt += (tiltTarget - tilt) * minf(1, dt * 10);
    if (st == BUTTERFLY) { lx = clampf(bfX / 40, -1, 1) * 1.6f * face; ly = clampf((bfY + 50) / 40, -1, 1) * 1.5f; }
    else if (st == YARN) { lx = clampf(yarnX / 40, -1, 1) * 1.6f * face; ly = 1.5f; }
    else { lx = clampf(dx / (90 * SC), -1, 1) * 1.6f * face; ly = wheelLook ? wheelLook : clampf(dy / (90 * SC), -1, 1) * 1.5f; }
    lookX += (lx - lookX) * minf(1, dt * 8); lookY += (ly - lookY) * minf(1, dt * 8);
    if (earTwitch > 0) earTwitch -= dt;

    if (hover && mv > .5f && (isFree() || st == BOX)) {     /* cursor rubbing the cat */
        purrUntil = t + .3f; Eyes(E_HAPPY, .4f); rubT += dt;
        if (rubT > 1.2f) { rubT = 0; hearts(1); }
        if (t - rubSay > 8) { rubSay = t; Say(pick(L"purr~", L"*rubs*", L"mrrrr <3", 0), 1.4f); }
    }
    if (isFree() && st != TYPE && !hover && path > 2200 * SC && sqrt(netX * netX + netY * netY) < path * .3f && d < 450 * SC) {
        Go(DIZZY); Say(L"@_@ so dizzy...", 2); path = 0; return;
    }
    switch (st) {
    case SIT: {
        float sleepAfter = night ? 12.f : 30.f; int aloof = t < aloofUntil;
        if (t - lastKey < .4f) { Go(TYPE); break; }
        if (cursorIdle > sleepAfter && t - lastKey > sleepAfter) { Go(SLEEP); Say(L"*yaaawn*", 2); break; }
        if (!aloof && !hover && d > 95 * SC && cursorIdle < .4f) { Go(WALK); break; }
        if (!aloof && !hover && d < 120 * SC && cursorIdle >= 1.3f && cursorIdle - dt < 1.3f && RI(3) == 0) { pounce((float)c.x, c.y + 34 * SC); break; }
        if ((nextIdle -= dt) < 0) { nextIdle = R(7, 16); idle(); }
        if (aloof) face = c.x > catX ? -1 : 1; else faceTo((float)c.x);
        if (R(0, 1) < dt * .08f) earTwitch = .35f;
        break; }
    case WALK: {
        float tx = c.x + (catX < c.x ? -62 : 62) * SC, ty = c.y + 58 * SC, wx = tx - catX, wy = ty - catY, wd = (float)sqrt(wx * wx + wy * wy), sp;
        if (wd < 6 * SC) { Go(SIT); faceTo((float)c.x); break; }
        running = wd > 220 * SC;
        sp = maxf(160 * SC, minf(1600 * SC, wd * 6)) * dt; if (sp > wd) sp = wd;
        catX += wx / wd * sp; catY += wy / wd * sp;
        if (fabs(wx) > 3) face = wx > 0 ? 1 : -1;
        break; }
    case SLEEP:
        if ((zT -= dt) < 0) { zT = 1.3f; emit(1, 34.f * face, -58, 9.f * face, -16, 2.4f, R(10, 14), RI(2) ? L"z" : L"Z"); }
        if (stT > 3 && mv > 2 && d < 130 * SC) { Go(STRETCH); Say(L"mrr..?", 1.5f); }
        else if (stT > 20 && mv > 2 && R(0, 1) < dt * .08f) { Go(STRETCH); Say(L"*stretch*", 1.5f); }
        break;
    case CROUCH: faceTo(jtX); if (stT > .75f) { jfX = catX; jfY = catY; Go(JUMP); } break;
    case JUMP: {
        float p = minf(1, stT / .42f);
        catX = jfX + (jtX - jfX) * p; catY = jfY + (jtY - jfY) * p - (float)sin(PI * p) * 55 * SC;
        if (p >= 1) { Go(LAND); sparkles(4, -6); if (RI(2)) Say(pick(L"got it!", L"mine!!", L"nya!", L"*proud*", 0), 1.5f); }
        break; }
    case LAND: if (stT > .3f) Go(SIT); break;
    case DANGLE: catX = (float)c.x; catY = c.y + 96 * SC; break;
    case GROOM: if (stT > 3.2f) Go(SIT); break;
    case EAT:
        foodLeft = maxf(.15f, 1 - stT / 4.2f);
        if ((crumbT -= dt) < 0) { crumbT = .3f; emit(6, R(-8, 8) * face, -30, R(-35, 35), -25, .8f, 2.5f, 0); }
        if (stT > 4.2f) {
            Go(SIT); Eyes(E_HAPPY, 1.5f);
            if (food == 0) {
                PMC pm; WCHAR buf[64]; int kb; trim(); pm.cb = sizeof pm; K32GetProcessMemoryInfo(GetCurrentProcess(), &pm, sizeof pm);
                kb = (int)(pm.ws / 1024); wsprintfW(buf, L"nom! ate my RAM, now %d.%d MB", kb / 1024, (kb % 1024) * 10 / 1024); Say(buf, 3.5f);
            } else { Say(L"yummy fish <3", 2.5f); hearts(3); }
        }
        break;
    case TYPE: if (t - lastKey > 1.3f) Go(SIT); break;
    case SPIN: face = ((int)(stT / .13f)) % 2 == 0 ? 1 : -1; if (stT > 1.8f) { Go(DIZZY); Say(L"@_@", 1.5f); } break;
    case STRETCH: if (stT > 1.6f) Go(SIT); break;
    case DIZZY: if (stT > 2) Go(SIT); break;
    case BOX:
        faceTo((float)c.x);
        if (stT > 9 || (stT > 2 && d > 350 * SC && cursorIdle < .3f)) { Go(LAND); hopT = t; Say(L"bye box~", 1.2f); }
        break;
    case YARN:
        yarnX += yarnV * dt; yarnV *= (float)pow(.3, dt); yarnRot += yarnV * dt * 4;
        if (stT < 7) {
            if (yarnX > 85 || yarnX < -85) { yarnX = clampf(yarnX, -85, 85); yarnV = -yarnV * .7f; }
            face = yarnX > 0 ? 1 : -1;
            if ((batT -= dt) < 0 && fabs(yarnX) < 32 && fabs(yarnV) < 60) {
                batT = .3f; yarnV = (yarnX >= 0 ? 1 : -1) * R(130, 220);
                if (RI(3) == 0) emit(1, yarnX * .5f, -70, 0, -20, .7f, 16, L"!");
            }
        } else {
            if (stT < 7 + dt) yarnV = (yarnX >= 0 ? 1 : -1) * 320.f;
            if (fabs(yarnX) > 170) { Go(SIT); Say(pick(L"come back yarn!", L"that was fun~", 0), 1.6f); }
        }
        break;
    case BUTTERFLY: {
        float tx, ty;
        if (stT < 4.5f) { tx = (float)sin(t * 1.3) * 55; ty = -78 + (float)sin(t * 2.6) * 18;
            if (R(0, 1) < dt * .8f) hopT = t; }
        else if (stT < 6.8f) { tx = 0; ty = -42; if (stT - dt < 5.3f && stT >= 5.3f) Say(L"!!", 1); }
        else { tx = bfX + 200; ty = bfY - 200; }
        bfX += (tx - bfX) * minf(1, dt * 3); bfY += (ty - bfY) * minf(1, dt * 3);
        if (stT < 4.5f) face = bfX > 0 ? 1 : -1;
        if (stT > 8.5f) { Go(SIT); Say(pick(L"bye butterfly~", L"come back!", 0), 1.6f); }
        break; }
    case FAN:
        if ((sweatT -= dt) < 0) { sweatT = .5f; emit(3, R(-30, 30), -78, R(-10, 10), -10, .9f, 1, 0); }
        if (stT > 4) Go(SIT);
        break;
    case DRINK: if (stT > 3.5f) { Go(STRETCH); Say(L"ahh~ refreshing! stretch too?", 2.5f); } break;
    case DANCE:
        if ((danceT -= dt) < 0) { danceT = .3f; face = -face; hopT = t; emit(7, R(-30, 30), -40, R(-15, 15), -35, 1, 1, 0); }
        if (stT > 2.6f) { Go(SIT); Eyes(E_HAPPY, 1); }
        break;
    case PEACE: if (stT > 1.8f) Go(SIT); break;
    }
    {
        int vl = GetSystemMetrics(SM_XVIRTUALSCREEN), vt = GetSystemMetrics(SM_YVIRTUALSCREEN);
        int vw = GetSystemMetrics(SM_CXVIRTUALSCREEN), vh = GetSystemMetrics(SM_CYVIRTUALSCREEN);
        catX = clampf(catX, vl + 40 * SC, vl + vw - 40 * SC); catY = clampf(catY, vt + 110 * SC, vt + vh - 2.f);
    }
}

/* ===================== drawing ===================== */
static void paw(float px, float py, int beans) {
    blob(FUR, px, py, 13, 10);
    if (beans) {
        ell_tl(px - 3, py - .5f, 6, 4.5f, PINK, 0, 0);
        ell_tl(px - 5.2f, py - 3.8f, 2.7f, 2.7f, PINK, 0, 0); ell_tl(px - 1.35f, py - 4.8f, 2.7f, 2.7f, PINK, 0, 0); ell_tl(px + 2.5f, py - 3.8f, 2.7f, 2.7f, PINK, 0, 0);
    } else { line2(px - 2, py + 1.5f, px - 2, py + 4.3f, 1.5f, OL); line2(px + 2, py + 1.5f, px + 2, py + 4.3f, 1.5f, OL); }
}
static void raised(float baseX, float toX, float toY, float k) { paw(baseX + (toX - baseX) * k, -4 + (toY + 4) * k, k > .5f); }
static void tail(const float *p) { bez(p, 12.5f, OL); bez(p, 7.4f, PATCH); }

static void ear(float hx, float hy, int side, float twist) {
    float p[6], inn[6], cx, cy; int i;
    p[0] = hx + side * 36; p[1] = hy - 8; p[2] = hx + side * 30; p[3] = hy - 44; p[4] = hx + side * 10; p[5] = hy - 29;
    if (twist != 0) {
        float mx = (p[0] + p[4]) / 2, my = (p[1] + p[5]) / 2, r = twist * side * PI / 180, ddx = p[2] - mx, ddy = p[3] - my;
        p[2] = mx + ddx * (float)cos(r) - ddy * (float)sin(r); p[3] = my + ddx * (float)sin(r) + ddy * (float)cos(r);
    }
    poly(p, 3, PATCH, OL, 2.6f);
    cx = (p[0] + p[2] + p[4]) / 3; cy = (p[1] + p[3] + p[5]) / 3 + 2;
    for (i = 0; i < 3; i++) { inn[2*i] = cx + (p[2*i] - cx) * .5f; inn[2*i+1] = cy + (p[2*i+1] - cy) * .5f; }
    poly(inn, 3, PINK, 0, 0);
}
static void bow(float cx, float cy) {
    float l[6], r[6];
    l[0] = cx; l[1] = cy; l[2] = cx - 9; l[3] = cy - 5.5f; l[4] = cx - 9; l[5] = cy + 5.5f;
    r[0] = cx; r[1] = cy; r[2] = cx + 9; r[3] = cy - 5.5f; r[4] = cx + 9; r[5] = cy + 5.5f;
    poly(l, 3, BOW, OL, 1.5f); poly(r, 3, BOW, OL, 1.5f); ell(cx, cy, 5.5f, 5.5f, BOW, OL, 1.5f);
}
static void nightcap(float hx, float hy) {
    float p[10];
    p[0] = hx - 34; p[1] = hy - 18; p[2] = hx - 16; p[3] = hy - 46; p[4] = hx + 16; p[5] = hy - 54; p[6] = hx + 46; p[7] = hy - 42; p[8] = hx + 32; p[9] = hy - 22;
    poly(p, 5, C(130,150,235), OL, 2.4f);
    star(hx - 4, hy - 36, 3, C(255,230,120)); star(hx + 18, hy - 42, 2.4f, C(255,230,120));
    line2(hx - 35, hy - 18, hx + 33, hy - 23, 9.6f, OL); line2(hx - 35, hy - 18, hx + 33, hy - 23, 7, WHITE);
    blob(WHITE, hx + 47, hy - 40, 11, 11);
}

static void face_draw(float hx, float hy, int eye, int mouth) {
    int s, i;
    for (s = -1; s <= 1; s += 2) {
        ell_tl(hx + s * 25.5f - 7.5f, hy + 12, 15, 7.5f, BLUSH, 0, 0);
        for (i = 0; i < 3; i++) { float lx = 21 + i * 3.5f; line2(hx + s * (lx + 1.5f), hy + 13.2f, hx + s * lx, hy + 17.2f, 1.1f, HATCH); }
        line2(hx + s * 35, hy + 8, hx + s * 44, hy + 6, 1.2f, WHISK); line2(hx + s * 35, hy + 13, hx + s * 43, hy + 15, 1.2f, WHISK);
    }
    for (s = -1; s <= 1; s += 2) {
        float ex = hx + s * 15 + lookX, ey = hy + 5 + lookY; int e = eye;
        if (e == E_WINK) e = s < 0 ? E_HAPPY : E_OPEN;
        if (e == E_CROSS) ex = hx + s * 15 - s * 2.5f;
        switch (e) {
        case E_BLINK: case E_SLEEP: arc(ex - 7, ey - 4, 14, 8, 10, 160, 2.2f, EYE); break;
        case E_HAPPY: lines3(ex - 6.5f, ey + 3, ex, ey - 3.5f, ex + 6.5f, ey + 3, 2.2f, EYE); break;
        case E_XX: lines3(ex + s * 5, ey - 4, ex - s * 4, ey, ex + s * 5, ey + 4, 2.2f, EYE); break;
        case E_WIDE: ell_tl(ex - 7, ey - 8, 14, 16, WHITE, EYE, 2.2f); ell_tl(ex - 2.5f, ey - 2.5f, 5, 6, EYE, 0, 0); break;
        case E_DIZZY: { float a = t * 500 * s; arc(ex - 6, ey - 6, 12, 12, a, 280, 2.2f, EYE); arc(ex - 2.5f, ey - 2.5f, 5, 5, a + 180, 260, 2.2f, EYE); break; }
        default: {
            float w = 15, h = e == E_FOCUS ? 12.f : 19.f;
            if (e == E_SPARKLE || e == E_HUNT || e == E_CROSS) { w = 17; h = 21; }
            ell(ex, ey, w, h, EYE, 0, 0);
            ell_tl(ex - w / 2 + 1.5f, ey, w - 3, h / 2 - 1, IRIS, 0, 0);
            if (e == E_SPARKLE) star(ex - 1.5f, ey - 2.5f, 4.5f, WHITE);
            else ell_tl(ex - w / 2 + 1.5f, ey - h / 2 + 1.5f, w * .48f, w * .48f, WHITE, 0, 0);
            ell_tl(ex + 1.5f, ey + h / 2 - 5.5f, 3.2f, 3.2f, WHITE, 0, 0);
            ell_tl(ex + 3, ey - h / 2 + 3.5f, 1.8f, 1.8f, WHITE, 0, 0);
            if (e == E_TEARY) ell_tl(ex - w / 2 - 1, ey + h / 2 - 5, w + 2, 6, TEAR, 0, 0);
        } }
    }
    ell_tl(hx - 2.2f, hy + 11, 4.4f, 3.2f, PINK, 0, 0);
    if (mouth == M_O) ell_tl(hx - 3, hy + 14.5f, 6, 6, MOUTH, OL, 1.5f);
    else {
        arc(hx - 4.5f, hy + 12.5f, 4.5f, 4, 0, 180, 1.5f, OL); arc(hx, hy + 12.5f, 4.5f, 4, 0, 180, 1.5f, OL);
        if (mouth == M_TONGUE) ell_tl(hx - 2, hy + 15.5f, 4, 4.2f, PINK, 0, 0);
    }
}

static void food_draw(float cx, float cy) {
    if (food == 0) {          /* a tiny RAM stick */
        float w = 32 * foodLeft, px;
        for (px = cx - w / 2 + 1.5f; px < cx + w / 2 - 2; px += 3) rectf(px, cy + 3.5f, 1.8f, 3, GOLD, 0, 0);
        rectf(cx - w / 2, cy - 4, w, 8, C(46,150,92), OL, 1.5f);
        for (px = cx - w / 2 + 2; px < cx + w / 2 - 6; px += 8) rectf(px, cy - 2.5f, 5.5f, 4, C(40,40,52), 0, 0);
    } else if (food == 1) {   /* a little fish */
        float w = 6 + 22 * foodLeft, p[6];
        p[0] = cx + w / 2 - 1; p[1] = cy; p[2] = cx + w / 2 + 7; p[3] = cy - 5; p[4] = cx + w / 2 + 7; p[5] = cy + 5;
        poly(p, 3, C(140,186,228), OL, 1.5f);
        ell(cx, cy, w, 10, C(140,186,228), OL, 1.5f); ell_tl(cx - w / 2 + 3, cy - 2, 2.2f, 2.2f, EYE, 0, 0);
    } else {                  /* a glass of water with a straw */
        float g[8], wtr[8], lvl = cy - 3 + (1 - foodLeft) * 8;
        line2(cx + 2, cy - 9, cx + 7, cy - 18, 2.2f, C(255,120,160));
        g[0] = cx - 7; g[1] = cy - 9; g[2] = cx + 7; g[3] = cy - 9; g[4] = cx + 5.5f; g[5] = cy + 8; g[6] = cx - 5.5f; g[7] = cy + 8;
        poly(g, 4, CA(130,210,240,255), OL, 1.5f);
        wtr[0] = cx - 6; wtr[1] = lvl; wtr[2] = cx + 6; wtr[3] = lvl; wtr[4] = cx + 5; wtr[5] = cy + 7; wtr[6] = cx - 5; wtr[7] = cy + 7;
        poly(wtr, 4, CA(190,100,180,245), 0, 0);
    }
}

static void fan_draw(float fx, float fy) {
    float p[2 + 2 * 9]; int i; float wob = (float)sin(t * 14) * 18;
    p[0] = fx; p[1] = fy;
    for (i = 0; i < 9; i++) { float a = (-150 + i * 15 + wob) * PI / 180; p[2 + 2*i] = fx + 13 * (float)cos(a); p[3 + 2*i] = fy + 13 * (float)sin(a); }
    poly(p, 10, C(140,210,255), OL, 1.5f);
    for (i = 1; i < 9; i += 2) line2(fx, fy, p[2 + 2*i], p[3 + 2*i], 1, OL);
}

static void box_back(void) {
    float p[8]; p[0] = -36; p[1] = -18; p[2] = -30; p[3] = -32; p[4] = 30; p[5] = -32; p[6] = 36; p[7] = -18;
    poly(p, 4, C(190,134,84), OL, 2.4f);
}
static void box_front(void) {
    float l[8], r[8];
    l[0] = -36; l[1] = -18; l[2] = -49; l[3] = -27; l[4] = -45; l[5] = -31; l[6] = -31; l[7] = -19;
    r[0] = 36; r[1] = -18; r[2] = 49; r[3] = -27; r[4] = 45; r[5] = -31; r[6] = 31; r[7] = -19;
    poly(l, 4, C(214,160,104), OL, 2.2f); poly(r, 4, C(214,160,104), OL, 2.2f);
    rectf(-36, -18, 72, 18, C(226,174,116), OL, 2.6f);
    rectf(-5, -18, 10, 18, CA(110,255,245,210), 0, 0);
    heart(0, -9, 4.5f, C(255,120,160));
    paw(-11, -18, 0); paw(11, -18, 0);
}

static void draw_cat(void) {
    /* chibi proportions: big head (78x64), tiny body (38x26), stubby paws */
    float bx = 0, by = -13, bw = 38, bh = 26, hx = 0, hy = -50, rot = tilt, sx = 1, sy = 1;
    float tailSw = (float)sin(t * 2.2) * 7, ph = t * (running ? 18 : 12), br;
    float kL = 0, kR = 0, lxT, lyT, rxT, ryT; int eye = -1, mouth = M_W, feet = 0, wrap = 0, hold = 0, inBox = 0, fan = 0;
    float tw;
    switch (st) {
    case WALK: { float bob = -(float)fabs(sin(ph)) * 4.5f; by += bob; bh = 24; bw = 42; hx = 5; hy = -48 + bob; feet = 1; tailSw = (float)sin(ph * .5f) * 6; break; }
    case SLEEP: bw = 52; bh = 22 + (float)sin(t * 2) * 1.5f; by = -11; hx = 10; hy = -36 + (float)sin(t * 2) * .8f; rot = 8; feet = 2; wrap = 1; eye = E_SLEEP; break;
    case CROUCH: by = -10; bw = 44; bh = 20; bx = (float)sin(t * 26) * 1.6f; hx = 10; hy = -40; rot = -4; feet = 4; eye = E_HUNT; tailSw = (float)sin(t * 20) * 9; break;
    case JUMP: sx = .92f; sy = 1.1f; feet = 5; eye = E_HUNT; mouth = M_O; hx = 6; break;
    case LAND: { float k = 1 - minf(1, stT / .3f); sx = 1 + .25f * k; sy = 1 - .22f * k; eye = E_HAPPY; break; }
    case DANGLE: by = -28; bw = 32; bh = 36; hy = -68; feet = 3; eye = dangleEye; mouth = dangleEye == E_WIDE ? M_O : M_W; tailSw = (float)sin(t * 3.2) * -6; break;
    case GROOM: eye = E_HAPPY; mouth = M_TONGUE; kR = (23 + (float)sin(t * 9) * 3) / 22; rot = -6; break;
    case EAT: eye = E_HAPPY; hold = 1; kL = kR = 1; mouth = sin(t * 14) > 0 ? M_O : M_W; break;
    case DRINK: eye = E_HAPPY; hold = 1; kL = kR = 1; break;
    case TYPE: { float lift = t - lastKey < .12f ? .27f : 0; if (pawFlip) kL = lift; else kR = lift; rot = (float)sin(t * 8) * 3; eye = t < eyesUntil ? -1 : E_FOCUS; break; }
    case SPIN: eye = E_WIDE; rot = (float)sin(t * 30) * 10; tailSw = (float)sin(t * 25) * 14; break;
    case STRETCH: { float k = (float)sin(PI * minf(1, stT / 1.6f)); bw = 38 + 14 * k; bh = 26 - 7 * k; by = -13 + 3 * k; hx = 10 * k; hy = -50 + 12 * k; mouth = k > .4f ? M_O : M_W; eye = E_SLEEP; feet = k > .3f ? 4 : 0; break; }
    case DIZZY: eye = E_DIZZY; mouth = M_O; rot = (float)sin(t * 5) * 10; break;
    case BOX: inBox = 1; hy = -44; break;
    case YARN: eye = fabs(yarnV) > 80 ? E_HUNT : -1; kR = batT > 0 ? batT / .3f : 0; tailSw = (float)sin(t * 9) * 9; break;
    case BUTTERFLY: eye = stT > 4.8f && stT < 6.8f ? E_CROSS : E_SPARKLE; kR = stT < 4.5f && sin(t * 6) > .6 ? 1.f : 0; mouth = stT > 4.8f && stT < 6.8f ? M_O : M_W; break;
    case FAN: eye = E_XX; kR = 1; fan = 1; break;
    case DANCE: eye = E_HAPPY; rot = (float)sin(t * 12) * 12; if (sin(t * 10) > 0) kL = .8f; else kR = .8f; tailSw = (float)sin(t * 12) * 12; break;
    case PEACE: eye = E_WINK; kR = 1; break;
    }
    if (eye < 0) eye = t < eyesUntil ? eyes : E_OPEN;
    if (t > blinkAt + .13f) blinkAt = t + (RI(5) == 0 ? .25f : R(2.5f, 5.5f));
    if ((eye == E_OPEN || eye == E_FOCUS) && t >= blinkAt) eye = E_BLINK;

    lxT = hold ? hx - 15 : hx - 10; lyT = hy + 30; rxT = hold ? hx + 15 : hx + 8; ryT = hy + 30;
    if (st == YARN) { rxT = hx + 26; ryT = -10; }
    if (st == FAN) { rxT = hx + 30; ryT = hy + 22; }
    if (st == PEACE) { rxT = hx + 34; ryT = hy - 6; }
    if (st == BUTTERFLY) { rxT = hx + 24; ryT = hy - 2; }

    scale(sx, sy);
    if (inBox) box_back();
    else {
        float tp[8];
        if (!wrap) {
            if (st == DANGLE) { tp[0] = bx - 6; tp[1] = by + bh * .35f; tp[2] = bx - 12; tp[3] = by + bh * .5f + 8; tp[4] = bx - 10 + tailSw; tp[5] = by + bh * .5f + 18; tp[6] = bx - 6 + tailSw * 1.5f; tp[7] = by + bh * .5f + 28; }
            else { tp[0] = bx - bw * .4f; tp[1] = by + bh * .2f; tp[2] = bx - bw * .82f; tp[3] = by + 2; tp[4] = bx - bw * .86f + tailSw * .5f; tp[5] = by - bh * .62f; tp[6] = bx - bw * .62f + tailSw; tp[7] = by - bh * .95f; }
            tail(tp);
        }
        if (feet == 0) { blob(FUR, bx - bw * .38f, -7, 14, 12); blob(FUR, bx + bw * .38f, -7, 14, 12); }
        blob(FUR, bx, by, bw, bh);
        if (wrap) { tp[0] = bx - bw * .46f; tp[1] = by + 4; tp[2] = bx - bw * .25f; tp[3] = by + 15; tp[4] = bx + bw * .25f; tp[5] = by + 15; tp[6] = bx + bw * .47f; tp[7] = by + 7; tail(tp); }
        switch (feet) {
        case 0: if (kL == 0) paw(bx - 8, -3.5f, 0); if (kR == 0) paw(bx + 8, -3.5f, 0); break;
        case 1: { int i; for (i = 0; i < 4; i++) {
                float o = ph + (i == 0 || i == 3 ? 0 : PI), lift = maxf(0, (float)sin(o)) * 4;
                paw((i < 2 ? bx - bw * .3f : bx + bw * .3f) + (i % 2 == 0 ? -4 : 4) + (float)cos(o) * 3, -3 - lift, 0); } break; }
        case 3: { float sw = (float)sin(t * 3.2 + 1) * 2, b = by + bh / 2;
                paw(bx - 12, b - 3 + sw, 1); paw(bx + 12, b - 3 - sw, 1); paw(bx - 5, b + 3 - sw, 1); paw(bx + 5, b + 3 + sw, 1); break; }
        case 4: paw(bx - bw * .38f, -3, 0); paw(bx + bw * .22f, -3, 0); paw(bx + bw * .42f, -3, 0); break;
        case 5: paw(bx + bw * .5f, by - 2, 1); paw(bx + bw * .42f, by + 5, 1); paw(bx - bw * .5f, by + bh * .4f, 0); break;
        }
    }

    push();
    translate(hx, hy + 26); rotate(rot); translate(-hx, -(hy + 26));
    tw = earTwitch > 0 ? (float)sin(t * 45) * 18 : 0;
    ear(hx, hy, -1, tw); ear(hx, hy, 1, 0);
    br = (float)sin(t * 2.4) * .8f;
    blob(FUR, hx, hy, 78 + br, 64 - br);
    line2(hx - 7, hy - 30, hx - 5, hy - 24, 2, STRIPE); line2(hx, hy - 31, hx, hy - 25, 2, STRIPE); line2(hx + 7, hy - 30, hx + 5, hy - 24, 2, STRIPE);
    if (night || st == SLEEP) nightcap(hx, hy);
    if (st != SLEEP && !inBox) { arc(hx - 16, hy + 25, 32, 11, 20, 140, 4.2f, COLLAR); bow(hx, hy + 36); }
    face_draw(hx, hy, eye, mouth);
    if (hold) food_draw(hx, hy + 24);
    if (fan) fan_draw(hx + 30, hy + 12);
    if (st == PEACE) { star(hx + 40, hy - 16, 5, C(255,214,90)); }
    pop();
    if (inBox) box_front();
    if (kL > 0) raised(bx - 8, lxT, lyT, kL);
    if (kR > 0) raised(bx + 8, rxT, ryT, kR);
}

static void yarn_draw(void) {
    float c[8], dir = yarnV >= 0 ? 1.f : -1.f, wig = (float)sin(t * 8) * 3;
    c[0] = yarnX - dir * 6; c[1] = -3; c[2] = yarnX - dir * 16; c[3] = -1 + wig; c[4] = yarnX - dir * 26; c[5] = -4 - wig; c[6] = yarnX - dir * 36; c[7] = -1;
    bez(c, 1.6f, C(220,90,130));
    ell(yarnX, -8, 17, 17, C(255,140,170), OL, 2.2f);
    push(); translate(yarnX, -8); rotate(yarnRot);
    arc(-6, -6, 12, 12, 200, 140, 1.4f, C(215,85,125)); arc(-8, -3, 16, 9, 190, 150, 1.4f, C(215,85,125)); arc(-3, -7, 9, 14, 120, 130, 1.4f, C(215,85,125));
    pop();
}
static void butterfly_draw(void) {
    float flap = .3f + .7f * (float)fabs(sin(t * 16));
    push(); translate(bfX, bfY); scale(flap, 1);
    ell(-5.5f, -3, 10, 9, C(205,175,255), OL, 1.4f); ell(5.5f, -3, 10, 9, C(205,175,255), OL, 1.4f);
    ell(-4, 3.5f, 7, 6, C(255,185,220), OL, 1.4f); ell(4, 3.5f, 7, 6, C(255,185,220), OL, 1.4f);
    pop();
    line2(bfX, bfY - 5, bfX, bfY + 6, 2.6f, OL);
    line2(bfX, bfY - 5, bfX - 3, bfY - 10, 1, OL); line2(bfX, bfY - 5, bfX + 3, bfY - 10, 1, OL);
}

static void doc(int ghost) {
    float p[10];
    p[0] = -7; p[1] = -9; p[2] = 3; p[3] = -9; p[4] = 7; p[5] = -5; p[6] = 7; p[7] = 9; p[8] = -7; p[9] = 9;
    poly(p, 5, WHITE, OL, 1.6f);
    lines3(3, -9, 3, -5, 7, -5, 1.6f, OL);
    if (ghost) { arc(-4.5f, 0, 3, 2.5f, 180, 180, 1.4f, OL); arc(1.5f, 0, 3, 2.5f, 180, 180, 1.4f, OL); ell(0, -13.5f, 12, 3.5f, 0, C(255,200,60), 1.8f); }
    else { line2(-4, -3, 2, -3, 1.2f, OL); line2(-4, 1, 4, 1, 1.2f, OL); line2(-4, 5, 3, 5, 1.2f, OL); }
}
static void particles_draw(void) {
    int i;
    for (i = 0; i < np; i++) {
        P *p = &ps[i];
        galpha = minf(1, (1 - p->life / p->max) * 2.2f);
        push(); translate(p->x, p->y);
        switch (p->kind) {
        case 0: { float k = minf(1, p->life / .15f) * p->size * 5; heart(0, 0, k, C(255,102,140)); break; }
        case 1: { int px = (int)(p->size * SC); if (px < 11) px = 11;
                  text_at(p->txt, 0, 0, px, p->txt[0] == L'?' ? C(120,190,255) : (p->txt[0] == L'z' || p->txt[0] == L'Z') ? C(150,170,235) : C(255,110,150), 1); break; }
        case 2: star(0, 0, p->size, C(255,214,90)); break;
        case 3: ell(0, 0, 4, 6, CA(190,120,190,255), 0, 0); break;
        case 4: translate((float)sin(p->life * 4) * 4, 0); doc(1); break;
        case 6: rectf(-1.2f, -1.2f, p->size, p->size, C(70,170,100), 0, 0); break;
        case 7: ell(0, 4, 6, 4.5f, C(255,120,160), OL, 1.2f); line2(2.6f, 4, 2.6f, -6, 1.4f, OL); line2(2.6f, -6, 6.5f, -3, 1.4f, OL); break;
        case 8: doc(0); break;
        }
        pop();
    }
    galpha = 1;
}
static void bubble_draw(float feetY) {
    Glyph *g; float k, fade, bw, bh, cx, bottom, top, u[5], tri[6]; M save;
    if (!bubble[0] || t > bubbleUntil) return;
    k = minf(1, (t - bubbleStart) / .18f); fade = minf(1, (bubbleUntil - t) / .25f);
    g = glyph(bubble, (int)(11 + 4 * SC));
    bw = g->w + 14.f; bh = g->h + 6.f;
    save = mat; ident(); galpha = k * fade;
    cx = clampf(W / 2.f, bw / 2 + 2, W - bw / 2 - 2);
    bottom = feetY - 100 * SC + (1 - k) * 6; top = bottom - 7 - bh;
    if (top < 1) { bottom += 1 - top; top = 1; }
    u[0] = cx; u[1] = top + bh / 2; u[2] = bw / 2; u[3] = bh / 2; u[4] = 8;
    shape(sd_rbox, u, cx - bw / 2, top, cx + bw / 2, top + bh, WHITE, OL, 2);
    tri[0] = cx - 6; tri[1] = bottom - 7.9f; tri[2] = cx + 6; tri[3] = bottom - 7.9f; tri[4] = cx; tri[5] = bottom + 1;
    poly(tri, 3, WHITE, 0, 0);
    line2(cx - 6, bottom - 6.6f, cx, bottom + 1, 2, OL); line2(cx, bottom + 1, cx + 6, bottom - 6.6f, 2, OL);
    glyph_draw(g, (int)(cx - g->w / 2), (int)(top + 3), OL);
    mat = save; galpha = 1;
}

static void render(void) {
    float feetY = H - 8 * SC, h = t - hopT; POINT dst, src; SIZE sz; BLENDFUNCTION bf;
    memset(pix, 0, W * H * 4);
    ident(); translate(W / 2.f, feetY); scale(SC, SC);
    push();
    if (h < .35f) translate(0, -(float)sin(PI * h / .35f) * 14);
    if (t < purrUntil) translate((float)sin(t * 70) * .7f, 0);
    if (st == DANGLE) { translate(0, -96); rotate((float)sin(t * 3.2) * 10); translate(0, 96); }
    scale((float)face, 1);
    draw_cat();
    pop();
    if (st == YARN) yarn_draw();
    if (st == BUTTERFLY) butterfly_draw();
    particles_draw();
    bubble_draw(feetY);
    dst.x = (int)(catX - W / 2.f); dst.y = (int)(catY - feetY); src.x = src.y = 0; sz.cx = W; sz.cy = H;
    bf.BlendOp = AC_SRC_OVER; bf.BlendFlags = 0; bf.SourceConstantAlpha = 255; bf.AlphaFormat = AC_SRC_ALPHA;
    UpdateLayeredWindow(hwnd, 0, &dst, &sz, memdc, &src, 0, &bf, ULW_ALPHA);
}

static void tick(void) {
    LARGE_INTEGER q; POINT c; float now, dt, mx, my, mv, dec; int i, hover; UINT iv;
    QueryPerformanceCounter(&q); now = (float)((double)(q.QuadPart - q0.QuadPart) / qf.QuadPart);
    dt = minf(.1f, now - lastT); lastT = now; t += dt; stT += dt;
    GetCursorPos(&c);
    mx = (float)(c.x - lastCur.x); my = (float)(c.y - lastCur.y); mv = (float)sqrt(mx * mx + my * my); lastCur = c;
    cursorIdle = mv > .5f ? 0 : cursorIdle + dt;
    dec = (float)pow(.15, dt); path = path * dec + mv; netX = netX * dec + mx; netY = netY * dec + my;
    hover = !held && WindowFromPoint(c) == hwnd;
    if ((folderPoll -= dt) < 0) { folderPoll = .5f; poll_folder(); }
    if ((secT -= dt) < 0) { secT = 1; every_second(); }
    brain(dt, c, mv, hover);
    for (i = np - 1; i >= 0; i--) {
        P *p = &ps[i]; p->life += dt;
        if (p->life > p->max) { ps[i] = ps[--np]; continue; }
        if (p->kind == 3 || p->kind == 6) p->vy += 260 * dt;
        p->x += p->vx * dt; p->y += p->vy * dt;
    }
    render();
    iv = st == SLEEP ? 90 : (st == WALK || st == JUMP || st == DANGLE) ? 15 : 33;
    if (iv != curInterval) { curInterval = iv; SetTimer(hwnd, 1, iv, 0); }
    if ((trimT -= dt) < 0) { trimT = 15; trim(); }
}

/* ===================== menu + autostart ===================== */
static const WCHAR RUNKEY[] = L"Software\\Microsoft\\Windows\\CurrentVersion\\Run";
static int autostart_get(void) {
    HKEY k; int on = 0;
    if (RegOpenKeyExW(HKEY_CURRENT_USER, RUNKEY, 0, KEY_READ, &k) == 0) { on = RegQueryValueExW(k, L"Mochi", 0, 0, 0, 0) == 0; RegCloseKey(k); }
    return on;
}
static void autostart_set(int on) {
    HKEY k; WCHAR exe[MAX_PATH], v[MAX_PATH + 4];
    if (RegOpenKeyExW(HKEY_CURRENT_USER, RUNKEY, 0, KEY_SET_VALUE, &k)) return;
    if (on) { GetModuleFileNameW(0, exe, MAX_PATH); wsprintfW(v, L"\"%s\"", exe); RegSetValueExW(k, L"Mochi", 0, REG_SZ, (BYTE *)v, (DWORD)(wcslen(v) + 1) * 2); }
    else RegDeleteValueW(k, L"Mochi");
    RegCloseKey(k);
}
static void show_menu(void) {
    HMENU m = CreatePopupMenu(); POINT c; int cmd;
    AppendMenuW(m, 0, 1, L"Pet Mochi"); AppendMenuW(m, 0, 2, L"Give a fish treat"); AppendMenuW(m, 0, 3, L"Eat some RAM");
    AppendMenuW(m, 0, 4, L"Play with yarn"); AppendMenuW(m, 0, 5, L"Sit in a box"); AppendMenuW(m, 0, 6, L"Chase a butterfly");
    AppendMenuW(m, 0, 8, L"Dance!"); AppendMenuW(m, 0, 7, L"Nap time"); AppendMenuW(m, MF_SEPARATOR, 0, 0);
    AppendMenuW(m, autostart_get() ? MF_CHECKED : 0, 9, L"Start with Windows"); AppendMenuW(m, 0, 10, L"Bye bye (quit)");
    GetCursorPos(&c); SetForegroundWindow(hwnd);
    cmd = TrackPopupMenu(m, TPM_RETURNCMD | TPM_RIGHTBUTTON, c.x, c.y, 0, hwnd, 0);
    PostMessageW(hwnd, WM_NULL, 0, 0); DestroyMenu(m);
    switch (cmd) {
    case 1: pet(); break;
    case 2: startEat(1); Say(L"FISH!!", 1.3f); break;
    case 3: startEat(0); Say(L"don't mind if I do", 1.5f); break;
    case 4: startYarn(); break;
    case 5: startBox(); break;
    case 6: startButterfly(); break;
    case 7: Go(SLEEP); Say(L"*yaaawn*", 2); break;
    case 8: dance(); break;
    case 9: autostart_set(!autostart_get()); break;
    case 10: DestroyWindow(hwnd); break;
    }
}

/* ===================== hooks + deleted-file watcher ===================== */
static HHOOK mh, kh;
static LRESULT CALLBACK mouse_ll(int n, WPARAM w, LPARAM l) {
    if (n >= 0 && (w == WM_LBUTTONDOWN || w == WM_RBUTTONDOWN || w == WM_MOUSEWHEEL)) {
        MLL *m = (MLL *)l;
        if (WindowFromPoint(m->pt) != hwnd) {
            if (w == WM_MOUSEWHEEL) on_wheel((short)HIWORD(m->data)); else on_click(m->pt.x, m->pt.y, w == WM_RBUTTONDOWN);
        }
    }
    return CallNextHookEx(0, n, w, l);
}
static LRESULT CALLBACK key_ll(int n, WPARAM w, LPARAM l) {
    if (n >= 0) on_key(((KLL *)l)->vk, w == WM_KEYDOWN || w == WM_SYSKEYDOWN);   /* key is checked, never stored */
    return CallNextHookEx(0, n, w, l);
}

#define NW 8
static WCHAR wdirs[NW][MAX_PATH]; static int nwd;
static DWORD WINAPI watcher(void *arg) {
    static char buf[NW][4096]; HANDLE h[NW], ev[NW]; OVERLAPPED ov[NW]; int i, n = 0;
    const DWORD filt = FILE_NOTIFY_CHANGE_FILE_NAME | FILE_NOTIFY_CHANGE_DIR_NAME;
    (void)arg;
    for (i = 0; i < nwd; i++) {
        HANDLE d = CreateFileW(wdirs[i], FILE_LIST_DIRECTORY, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, 0, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OVERLAPPED, 0);
        if (d == INVALID_HANDLE_VALUE) continue;
        h[n] = d; ev[n] = CreateEventW(0, FALSE, FALSE, 0); memset(&ov[n], 0, sizeof ov[n]); ov[n].hEvent = ev[n];
        ReadDirectoryChangesW(d, buf[n], sizeof buf[n], TRUE, filt, 0, &ov[n], 0); n++;
    }
    if (!n) return 0;
    for (;;) {
        DWORD r = WaitForMultipleObjects(n, ev, FALSE, INFINITE), got; int k = (int)(r - WAIT_OBJECT_0);
        if (k < 0 || k >= n) return 0;
        if (GetOverlappedResult(h[k], &ov[k], &got, FALSE) && got) {
            FILE_NOTIFY_INFORMATION *f = (FILE_NOTIFY_INFORMATION *)buf[k];
            for (;;) {
                if (f->Action == FILE_ACTION_REMOVED) {
                    WCHAR name[MAX_PATH]; int len = (int)(f->FileNameLength / 2), b = 0, j; const WCHAR *ext;
                    if (len >= MAX_PATH) len = MAX_PATH - 1;
                    memcpy(name, f->FileName, len * 2); name[len] = 0;
                    for (j = 0; j < len; j++) if (name[j] == L'\\') b = j + 1;
                    ext = wcsrchr(name + b, L'.');
                    if (name[b] != L'~' && name[b] != L'.' && !(ext && (!_wcsicmp(ext, L".tmp") || !_wcsicmp(ext, L".crdownload") || !_wcsicmp(ext, L".part") || !_wcsicmp(ext, L".partial")))) {
                        wcsncpy(gdel, name + b, 63); gdel[63] = 0; PostMessageW(hwnd, WM_APP + 1, 0, 0);
                    }
                }
                if (!f->NextEntryOffset) break;
                f = (FILE_NOTIFY_INFORMATION *)((char *)f + f->NextEntryOffset);
            }
        }
        ReadDirectoryChangesW(h[k], buf[k], sizeof buf[k], TRUE, filt, 0, &ov[k], 0);
    }
}
static void add_dir(const WCHAR *home, const WCHAR *sub) {
    if (nwd >= NW) return;
    wsprintfW(wdirs[nwd], L"%s\\%s", home, sub);
    if (GetFileAttributesW(wdirs[nwd]) != INVALID_FILE_ATTRIBUTES) nwd++;
}

static LRESULT CALLBACK wndproc(HWND h, UINT m, WPARAM w, LPARAM l) {
    switch (m) {
    case WM_TIMER: tick(); return 0;
    case WM_MOUSEACTIVATE: return MA_NOACTIVATE;
    case WM_LBUTTONDOWN: held = 1; GetCursorPos(&heldAt); SetCapture(h); return 0;
    case WM_MOUSEMOVE:
        if (held && st != DANGLE) {
            POINT c; GetCursorPos(&c);
            if (abs(c.x - heldAt.x) + abs(c.y - heldAt.y) > 6) { Go(DANGLE); dangleEye = RI(2) ? E_WIDE : E_HAPPY; Say(pick(L"wheee!", L"put me down~", L"nya?!", L"uppies!", 0), 1.8f); }
        }
        return 0;
    case WM_LBUTTONUP:
        if (!held) return 0; held = 0; ReleaseCapture();
        if (st == DANGLE) { Go(LAND); Say(L"mrrp!", 1.2f); } else pet();
        return 0;
    case WM_LBUTTONDBLCLK: dance(); return 0;
    case WM_RBUTTONUP: show_menu(); return 0;
    case WM_APP + 1: on_delete(); return 0;
    case WM_DESTROY: PostQuitMessage(0); return 0;
    }
    return DefWindowProcW(h, m, w, l);
}

int WINAPI WinMain(HINSTANCE hi, HINSTANCE prev, LPSTR cmd, int show) {
    WNDCLASSW wc; BITMAPINFO bi; HDC sdc; HBITMAP dib; RECT wa; MSG msg; WCHAR home[MAX_PATH]; SYSTEMTIME lt;
    (void)prev; (void)cmd; (void)show;
    CreateMutexW(0, TRUE, L"MochiDesktopCatC");
    if (GetLastError() == ERROR_ALREADY_EXISTS) return 0;   /* only one Mochi at a time */
    SetProcessDPIAware();
    sdc = GetDC(0); SC = GetDeviceCaps(sdc, LOGPIXELSX) / 96.f * CAT_SIZE; ReleaseDC(0, sdc);
    W = (int)(260 * SC); if (W < 240) W = 240; H = (int)(180 * SC) + 30;

    memset(&bi, 0, sizeof bi); bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER); bi.bmiHeader.biWidth = W;
    bi.bmiHeader.biHeight = -H; bi.bmiHeader.biPlanes = 1; bi.bmiHeader.biBitCount = 32;
    memdc = CreateCompatibleDC(0); dib = CreateDIBSection(memdc, &bi, DIB_RGB_COLORS, (void **)&pix, 0, 0); SelectObject(memdc, dib);

    memset(&wc, 0, sizeof wc); wc.style = CS_DBLCLKS; wc.lpfnWndProc = wndproc; wc.hInstance = hi;
    wc.hCursor = LoadCursor(0, IDC_HAND); wc.lpszClassName = L"MochiCat"; RegisterClassW(&wc);
    SystemParametersInfoW(SPI_GETWORKAREA, 0, &wa, 0);
    catX = wa.right - 140 * SC; catY = wa.bottom - 6 * SC;
    hwnd = CreateWindowExW(WS_EX_LAYERED | WS_EX_TOOLWINDOW | WS_EX_TOPMOST | 0x08000000 /*NOACTIVATE*/, L"MochiCat", L"Mochi", WS_POPUP, 0, 0, W, H, 0, 0, hi, 0);
    ShowWindow(hwnd, SW_SHOWNOACTIVATE);

    mh = SetWindowsHookExW(WH_MOUSE_LL, mouse_ll, hi, 0);
    kh = SetWindowsHookExW(WH_KEYBOARD_LL, key_ll, hi, 0);
    capsOn = GetKeyState(VK_CAPITAL) & 1;

    if (GetEnvironmentVariableW(L"USERPROFILE", home, MAX_PATH)) {
        add_dir(home, L"Desktop"); add_dir(home, L"Documents"); add_dir(home, L"Downloads"); add_dir(home, L"Pictures");
        add_dir(home, L"Videos"); add_dir(home, L"Music"); add_dir(home, L"OneDrive\\Desktop"); add_dir(home, L"OneDrive\\Documents");
    }
    CloseHandle(CreateThread(0, 64 * 1024, watcher, 0, STACK_SIZE_PARAM_IS_A_RESERVATION, 0));

    QueryPerformanceFrequency(&qf); QueryPerformanceCounter(&q0);
    rs ^= (unsigned)q0.QuadPart | 1;
    GetCursorPos(&lastCur);
    GetLocalTime(&lt);
    Say(lt.wHour >= 22 || lt.wHour < 5 ? L"it's late... *yawn* hi~" : lt.wHour < 12 ? L"good morning! nya~" : lt.wHour < 17 ? L"good afternoon~ I'm Mochi" : L"good evening~ nya", 3);
    curInterval = 33; SetTimer(hwnd, 1, 33, 0);

    while (GetMessageW(&msg, 0, 0, 0) > 0) { TranslateMessage(&msg); DispatchMessageW(&msg); }
    UnhookWindowsHookEx(mh); UnhookWindowsHookEx(kh);
    return 0;
}
