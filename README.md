# Mochi

A tiny chibi puppy that lives on your Windows desktop. It follows the cursor, reacts to clicks, typing and shortcuts, wags its tail, naps at night and reminds you to drink water.

- One C file (`mochi.c`), Win32 + GDI only, its own anti-aliased drawing code
- About 75 KB exe, about 1 MB RAM, under 1% CPU

## Run

Download `Mochi.exe` and double-click it. Right-click the puppy for the menu (including quit).

## Build

Needs [Tiny C Compiler](https://bellard.org/tcc/) 0.9.27 at `D:\tcc` (edit `build.cmd` for another path), then run `build.cmd`.
Build 32-bit: the 64-bit TCC 0.9.27 mangles computed float arguments. `test_raster.c` checks for that.
