// Float RGB stdin/stdout adapter for Intel Open Image Denoise 1.x.
#include <math.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
void *oidnNewDevice(int);
void oidnSetDevice1i(void *, const char *, int);
void oidnCommitDevice(void *);
void *oidnNewFilter(void *, const char *);
void oidnSetSharedFilterImage(void *, const char *, void *, int, size_t, size_t,
                              size_t, size_t, size_t);
void oidnSetFilter1b(void *, const char *, bool);
void oidnCommitFilter(void *);
void oidnExecuteFilter(void *);
int oidnGetDeviceError(void *, const char **);
int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  int w = atoi(argv[1]), h = atoi(argv[2]);
  if (w < 1 || h < 1 || w > 10000 || h > 10000)
    return 1;
  int n = w * h * 3;
  float *src = calloc(n, 4), *dst = calloc(n, 4);
  if (!src || !dst || fread(src, 4, n, stdin) != n)
    return 1;
  float *albedo = calloc(n, 4);
  if (!albedo || fread(albedo, 4, n, stdin) != n)
    return 3;
  void *d = oidnNewDevice(1);
  oidnSetDevice1i(d, "numThreads", 8);
  oidnCommitDevice(d);
  void *f = oidnNewFilter(d, "RT");
  oidnSetSharedFilterImage(f, "color", src, 3, w, h, 0, 0, 0);
  oidnSetSharedFilterImage(f, "output", dst, 3, w, h, 0, 0, 0);
  oidnSetSharedFilterImage(f, "albedo", albedo, 3, w, h, 0, 0, 0);
  oidnSetFilter1b(f, "srgb", true);
  oidnCommitFilter(f);
  oidnExecuteFilter(f);
  const char *err;
  if (oidnGetDeviceError(d, &err)) {
    fprintf(stderr, "%s\n", err);
    return 2;
  }
  // Blend back a fraction of the raw textile detail, leaving the neutral sweep
  // clean.
  for (int i = 0; i < n; i += 3) {
    float keep = fminf(1, 2.5f * (fabsf(albedo[i] - albedo[i + 2]) +
                                  fabsf(albedo[i + 1] - albedo[i + 2])));
    float weight = .21 * keep;
    for (int j = i; j < i + 3; j++)
      dst[j] = dst[j] * (1 - weight) + src[j] * weight;
  }
  return fwrite(dst, 4, n, stdout) == n ? 0 : 1;
}
