#include <poll.h>
#include <stdint.h>
#include <unistd.h>

#ifdef __APPLE__
#include <dlfcn.h>

/* Lean links with its own system files, which can't find macOS frameworks,
   so look up CoreGraphics at runtime instead. */
typedef uint64_t (*FlagsStateFn)(int32_t);
static FlagsStateFn flags_state(void) {
  static FlagsStateFn fn = 0;
  static int looked = 0;
  if (!looked) {
    looked = 1;
    void *cg = dlopen("/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics", RTLD_LAZY);
    if (cg) fn = (FlagsStateFn)dlsym(cg, "CGEventSourceFlagsState");
  }
  return fn;
}
#endif

/* 1 when Caps Lock is on. Terminals never send anything for Caps Lock, so ask macOS.
   macOS reports the Caps Lock light, not whether the key is held down. */
uint8_t game2048_caps_lock_on(void) {
#ifdef __APPLE__
  const int32_t combined_session_state = 0;
  const uint64_t alpha_shift_mask = 0x10000;
  FlagsStateFn fn = flags_state();
  return fn && (fn(combined_session_state) & alpha_shift_mask) != 0;
#else
  return 0;
#endif
}

/* Next byte from stdin, waiting at most timeout_ms.
   Returns -1 if nothing came in time, -2 at end of input. */
uint32_t game2048_read_byte(uint32_t timeout_ms) {
  struct pollfd p = {.fd = 0, .events = POLLIN};
  if (poll(&p, 1, (int)timeout_ms) <= 0) return (uint32_t)-1;
  unsigned char c;
  if (read(0, &c, 1) != 1) return (uint32_t)-2;
  return c;
}
