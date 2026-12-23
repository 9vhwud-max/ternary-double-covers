import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot0 : Nat := 0x4000200050000030104030000000000

private theorem r0x0 : EmptyBand pivot0 0 37 := by
  apply band_ok; decide +kernel

private theorem r0x1 : EmptyBand pivot0 37 92 := by
  apply band_ok; decide +kernel

private theorem r0x2 : EmptyBand pivot0 92 118 := by
  apply band_ok; decide +kernel

private theorem r0x3 : EmptyBand pivot0 118 126 := by
  apply band_ok; decide +kernel

private theorem r0x4 : EmptyBand pivot0 126 137 := by
  apply band_ok; decide +kernel

private theorem r0x5 : EmptyBand pivot0 137 150 := by
  apply band_ok; decide +kernel

private theorem r0x6 : EmptyBand pivot0 150 156 := by
  apply band_ok; decide +kernel

private theorem r0x7 : EmptyBand pivot0 156 168 := by
  apply band_ok; decide +kernel

private theorem r0x8 : EmptyBand pivot0 168 170 := by
  apply band_ok; decide +kernel

private theorem r0x9 : EmptyBand pivot0 170 173 := by
  apply band_ok; decide +kernel

private theorem r0x10 : EmptyBand pivot0 173 176 := by
  apply band_ok; decide +kernel

private theorem r0x11 : EmptyBand pivot0 176 177 := by
  apply band_ok; decide +kernel

private theorem r0x12 : EmptyBand pivot0 177 183 := by
  apply band_ok; decide +kernel

private theorem r0x13 : EmptyBand pivot0 183 194 := by
  apply band_ok; decide +kernel

private theorem r0x14 : EmptyBand pivot0 194 200 := by
  apply band_ok; decide +kernel

private theorem r0x15 : EmptyBand pivot0 200 201 := by
  apply band_ok; decide +kernel

private theorem r0x16 : EmptyBand pivot0 201 213 := by
  apply band_ok; decide +kernel

private theorem r0x17 : EmptyBand pivot0 213 218 := by
  apply band_ok; decide +kernel

private theorem r0x18 : EmptyBand pivot0 218 219 := by
  apply band_ok; decide +kernel

private theorem r0x19 : EmptyBand pivot0 219 222 := by
  apply band_ok; decide +kernel

private theorem r0x20 : EmptyBand pivot0 222 224 := by
  apply band_ok; decide +kernel

private theorem r0x21y0 : EmptyStrip pivot0 224 0 134 := by
  apply strip_ok; decide +kernel
private theorem r0x21y1 : EmptyStrip pivot0 224 134 205 := by
  apply strip_ok; decide +kernel
private theorem r0x21y2 : EmptyStrip pivot0 224 205 225 := by
  apply strip_ok; decide +kernel
private theorem r0x21 : EmptyBand pivot0 224 225 :=
  EmptyBand.single (EmptyStrip.join r0x21y0 (EmptyStrip.join r0x21y1 r0x21y2))

private theorem r0x22 : EmptyBand pivot0 225 228 := by
  apply band_ok; decide +kernel

private theorem r0x23 : EmptyBand pivot0 228 237 := by
  apply band_ok; decide +kernel

private theorem r0x24 : EmptyBand pivot0 237 246 := by
  apply band_ok; decide +kernel

private theorem r0x25 : EmptyBand pivot0 246 248 := by
  apply band_ok; decide +kernel

private theorem r0x26 : EmptyBand pivot0 248 250 := by
  apply band_ok; decide +kernel

private theorem r0x27 : EmptyBand pivot0 250 252 := by
  apply band_ok; decide +kernel

private theorem r0x28 : EmptyBand pivot0 252 261 := by
  apply band_ok; decide +kernel

private theorem r0x29 : EmptyBand pivot0 261 266 := by
  apply band_ok; decide +kernel

private theorem r0x30 : EmptyBand pivot0 266 270 := by
  apply band_ok; decide +kernel

private theorem r0x31 : EmptyBand pivot0 270 272 := by
  apply band_ok; decide +kernel

private theorem r0x32y0 : EmptyStrip pivot0 272 0 118 := by
  apply strip_ok; decide +kernel
private theorem r0x32y1 : EmptyStrip pivot0 272 118 183 := by
  apply strip_ok; decide +kernel
private theorem r0x32y2 : EmptyStrip pivot0 272 183 273 := by
  apply strip_ok; decide +kernel
private theorem r0x32 : EmptyBand pivot0 272 273 :=
  EmptyBand.single (EmptyStrip.join r0x32y0 (EmptyStrip.join r0x32y1 r0x32y2))

private theorem r0x33 : EmptyBand pivot0 273 277 := by
  apply band_ok; decide +kernel

private theorem r0x34 : EmptyBand pivot0 277 279 := by
  apply band_ok; decide +kernel

private theorem r0x35 : EmptyBand pivot0 279 284 := by
  apply band_ok; decide +kernel

private theorem r0x36 : EmptyBand pivot0 284 290 := by
  apply band_ok; decide +kernel

private theorem r0x37 : EmptyBand pivot0 290 291 := by
  apply band_ok; decide +kernel

private theorem r0x38 : EmptyBand pivot0 291 294 := by
  apply band_ok; decide +kernel

private theorem r0x39 : EmptyBand pivot0 294 296 := by
  apply band_ok; decide +kernel

private theorem r0x40y0 : EmptyStrip pivot0 296 0 152 := by
  apply strip_ok; decide +kernel
private theorem r0x40y1 : EmptyStrip pivot0 296 152 297 := by
  apply strip_ok; decide +kernel
private theorem r0x40 : EmptyBand pivot0 296 297 :=
  EmptyBand.single (EmptyStrip.join r0x40y0 r0x40y1)

private theorem r0x41 : EmptyBand pivot0 297 299 := by
  apply band_ok; decide +kernel

private theorem r0x42 : EmptyBand pivot0 299 301 := by
  apply band_ok; decide +kernel

private theorem r0x43 : EmptyBand pivot0 301 303 := by
  apply band_ok; decide +kernel

private theorem r0x44 : EmptyBand pivot0 303 307 := by
  apply band_ok; decide +kernel

private theorem r0x45 : EmptyBand pivot0 307 314 := by
  apply band_ok; decide +kernel

private theorem r0x46y0 : EmptyStrip pivot0 314 0 148 := by
  apply strip_ok; decide +kernel
private theorem r0x46y1 : EmptyStrip pivot0 314 148 312 := by
  apply strip_ok; decide +kernel
private theorem r0x46y2 : EmptyStrip pivot0 314 312 315 := by
  apply strip_ok; decide +kernel
private theorem r0x46 : EmptyBand pivot0 314 315 :=
  EmptyBand.single (EmptyStrip.join r0x46y0 (EmptyStrip.join r0x46y1 r0x46y2))

private theorem r0x47 : EmptyBand pivot0 315 318 := by
  apply band_ok; decide +kernel

private theorem r0x48 : EmptyBand pivot0 318 320 := by
  apply band_ok; decide +kernel

private theorem r0x49y0 : EmptyStrip pivot0 320 0 120 := by
  apply strip_ok; decide +kernel
private theorem r0x49y1 : EmptyStrip pivot0 320 120 203 := by
  apply strip_ok; decide +kernel
private theorem r0x49y2 : EmptyStrip pivot0 320 203 302 := by
  apply strip_ok; decide +kernel
private theorem r0x49y3 : EmptyStrip pivot0 320 302 321 := by
  apply strip_ok; decide +kernel
private theorem r0x49 : EmptyBand pivot0 320 321 :=
  EmptyBand.single (EmptyStrip.join (EmptyStrip.join r0x49y0 r0x49y1) (EmptyStrip.join r0x49y2 r0x49y3))

private theorem r0x50 : EmptyBand pivot0 321 322 := by
  apply band_ok; decide +kernel

private theorem r0x51 : EmptyBand pivot0 322 323 := by
  apply band_ok; decide +kernel

private theorem r0x52 : EmptyBand pivot0 323 324 := by
  apply band_ok; decide +kernel

private theorem r0x53 : EmptyBand pivot0 324 325 := by
  apply band_ok; decide +kernel

private theorem r0x54 : EmptyBand pivot0 325 327 := by
  apply band_ok; decide +kernel

private theorem r0x55 : EmptyBand pivot0 327 328 := by
  apply band_ok; decide +kernel

private theorem r0x56 : EmptyBand pivot0 328 329 := by
  apply band_ok; decide +kernel

private theorem r0x57 : EmptyBand pivot0 329 330 := by
  apply band_ok; decide +kernel

private theorem r0x58y0 : EmptyStrip pivot0 330 0 272 := by
  apply strip_ok; decide +kernel
private theorem r0x58y1 : EmptyStrip pivot0 330 272 329 := by
  apply strip_ok; decide +kernel
private theorem r0x58y2 : EmptyStrip pivot0 330 329 331 := by
  apply strip_ok; decide +kernel
private theorem r0x58 : EmptyBand pivot0 330 331 :=
  EmptyBand.single (EmptyStrip.join r0x58y0 (EmptyStrip.join r0x58y1 r0x58y2))

private theorem r0x59 : EmptyBand pivot0 331 333 := by
  apply band_ok; decide +kernel

private theorem r0x60 : EmptyBand pivot0 333 336 := by
  apply band_ok; decide +kernel

private theorem r0x61 : EmptyBand pivot0 336 338 := by
  apply band_ok; decide +kernel

private theorem r0x62y0 : EmptyStrip pivot0 338 0 74 := by
  apply strip_ok; decide +kernel
private theorem r0x62y1 : EmptyStrip pivot0 338 74 128 := by
  apply strip_ok; decide +kernel
private theorem r0x62y2 : EmptyStrip pivot0 338 128 188 := by
  apply strip_ok; decide +kernel
private theorem r0x62y3 : EmptyStrip pivot0 338 188 303 := by
  apply strip_ok; decide +kernel
private theorem r0x62y4 : EmptyStrip pivot0 338 303 333 := by
  apply strip_ok; decide +kernel
private theorem r0x62y5 : EmptyStrip pivot0 338 333 339 := by
  apply strip_ok; decide +kernel
private theorem r0x62 : EmptyBand pivot0 338 339 :=
  EmptyBand.single (EmptyStrip.join (EmptyStrip.join r0x62y0 (EmptyStrip.join r0x62y1 r0x62y2)) (EmptyStrip.join r0x62y3 (EmptyStrip.join r0x62y4 r0x62y5)))

private theorem r0x63y0 : EmptyStrip pivot0 339 0 219 := by
  apply strip_ok; decide +kernel
private theorem r0x63y1 : EmptyStrip pivot0 339 219 333 := by
  apply strip_ok; decide +kernel
private theorem r0x63y2 : EmptyStrip pivot0 339 333 340 := by
  apply strip_ok; decide +kernel
private theorem r0x63 : EmptyBand pivot0 339 340 :=
  EmptyBand.single (EmptyStrip.join r0x63y0 (EmptyStrip.join r0x63y1 r0x63y2))

private theorem r0x64 : EmptyBand pivot0 340 342 := by
  apply band_ok; decide +kernel

private theorem r0x65y0 : EmptyStrip pivot0 342 0 294 := by
  apply strip_ok; decide +kernel
private theorem r0x65y1 : EmptyStrip pivot0 342 294 343 := by
  apply strip_ok; decide +kernel
private theorem r0x65 : EmptyBand pivot0 342 343 :=
  EmptyBand.single (EmptyStrip.join r0x65y0 r0x65y1)

private theorem r0x66 : EmptyBand pivot0 343 344 := by
  apply band_ok; decide +kernel

private theorem r0x67y0 : EmptyStrip pivot0 344 0 29 := by
  apply strip_ok; decide +kernel
private theorem r0x67y1 : EmptyStrip pivot0 344 29 56 := by
  apply strip_ok; decide +kernel
private theorem r0x67y2 : EmptyStrip pivot0 344 56 118 := by
  apply strip_ok; decide +kernel
private theorem r0x67y3 : EmptyStrip pivot0 344 118 127 := by
  apply strip_ok; decide +kernel
private theorem r0x67y4 : EmptyStrip pivot0 344 127 156 := by
  apply strip_ok; decide +kernel
private theorem r0x67y5 : EmptyStrip pivot0 344 156 215 := by
  apply strip_ok; decide +kernel
private theorem r0x67y6 : EmptyStrip pivot0 344 215 261 := by
  apply strip_ok; decide +kernel
private theorem r0x67y7 : EmptyStrip pivot0 344 261 296 := by
  apply strip_ok; decide +kernel
private theorem r0x67y8 : EmptyStrip pivot0 344 296 321 := by
  apply strip_ok; decide +kernel
private theorem r0x67y9 : EmptyStrip pivot0 344 321 339 := by
  apply strip_ok; decide +kernel
private theorem r0x67y10 : EmptyStrip pivot0 344 339 345 := by
  apply strip_ok; decide +kernel
private theorem r0x67 : EmptyBand pivot0 344 345 :=
  EmptyBand.single (EmptyStrip.join (EmptyStrip.join (EmptyStrip.join r0x67y0 r0x67y1) (EmptyStrip.join r0x67y2 (EmptyStrip.join r0x67y3 r0x67y4))) (EmptyStrip.join (EmptyStrip.join r0x67y5 (EmptyStrip.join r0x67y6 r0x67y7)) (EmptyStrip.join r0x67y8 (EmptyStrip.join r0x67y9 r0x67y10))))

theorem exclusion0 : EmptyBand 0x4000200050000030104030000000000 0 345 :=
  (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join r0x0 r0x1) (EmptyBand.join r0x2 r0x3))
    (EmptyBand.join (EmptyBand.join r0x4 r0x5) (EmptyBand.join r0x6 r0x7)))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r0x8 r0x9) (EmptyBand.join r0x10 r0x11))
    (EmptyBand.join (EmptyBand.join r0x12 r0x13) (EmptyBand.join r0x14 (EmptyBand.join r0x15 r0x16)))))
    (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join r0x17 r0x18) (EmptyBand.join r0x19 r0x20))
    (EmptyBand.join (EmptyBand.join r0x21 r0x22) (EmptyBand.join r0x23 r0x24)))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r0x25 r0x26) (EmptyBand.join r0x27 r0x28))
    (EmptyBand.join (EmptyBand.join r0x29 r0x30) (EmptyBand.join r0x31 (EmptyBand.join r0x32 r0x33))))))
    (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r0x34 r0x35) (EmptyBand.join r0x36 r0x37))
    (EmptyBand.join (EmptyBand.join r0x38 r0x39) (EmptyBand.join r0x40 r0x41)))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r0x42 r0x43) (EmptyBand.join r0x44 r0x45))
    (EmptyBand.join (EmptyBand.join r0x46 r0x47) (EmptyBand.join r0x48 (EmptyBand.join r0x49 r0x50)))))
    (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join r0x51 r0x52) (EmptyBand.join r0x53 r0x54))
    (EmptyBand.join (EmptyBand.join r0x55 r0x56) (EmptyBand.join r0x57 r0x58)))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r0x59 r0x60) (EmptyBand.join r0x61 r0x62))
    (EmptyBand.join (EmptyBand.join r0x63 r0x64) (EmptyBand.join r0x65 (EmptyBand.join r0x66 r0x67)))))))

end Ternary.Quill
