@echo off
rem Builds Mochi.exe with Tiny C Compiler (D:\tcc). Plain C, Win32 only.
rem 32-bit on purpose: TCC 0.9.27 x64 mangles computed float arguments.
cd /d "%~dp0"
D:\tcc\i386-win32-tcc.exe -mwindows -Wall mochi.c -luser32 -lgdi32 -ladvapi32 -o Mochi.exe
