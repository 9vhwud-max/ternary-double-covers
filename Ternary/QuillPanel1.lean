import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot1 : Nat := 0x4000300050000030004030000000000

private theorem r1x0 : EmptyBand pivot1 0 90 := by
  apply band_ok; decide +kernel

private theorem r1x1 : EmptyBand pivot1 90 125 := by
  apply band_ok; decide +kernel

private theorem r1x2 : EmptyBand pivot1 125 140 := by
  apply band_ok; decide +kernel

private theorem r1x3 : EmptyBand pivot1 140 156 := by
  apply band_ok; decide +kernel

private theorem r1x4 : EmptyBand pivot1 156 170 := by
  apply band_ok; decide +kernel

private theorem r1x5 : EmptyBand pivot1 170 175 := by
  apply band_ok; decide +kernel

private theorem r1x6 : EmptyBand pivot1 175 183 := by
  apply band_ok; decide +kernel

private theorem r1x7 : EmptyBand pivot1 183 198 := by
  apply band_ok; decide +kernel

private theorem r1x8 : EmptyBand pivot1 198 200 := by
  apply band_ok; decide +kernel

private theorem r1x9 : EmptyBand pivot1 200 203 := by
  apply band_ok; decide +kernel

private theorem r1x10 : EmptyBand pivot1 203 215 := by
  apply band_ok; decide +kernel

private theorem r1x11 : EmptyBand pivot1 215 221 := by
  apply band_ok; decide +kernel

private theorem r1x12 : EmptyBand pivot1 221 224 := by
  apply band_ok; decide +kernel

private theorem r1x13 : EmptyBand pivot1 224 226 := by
  apply band_ok; decide +kernel

private theorem r1x14 : EmptyBand pivot1 226 234 := by
  apply band_ok; decide +kernel

private theorem r1x15 : EmptyBand pivot1 234 240 := by
  apply band_ok; decide +kernel

private theorem r1x16 : EmptyBand pivot1 240 246 := by
  apply band_ok; decide +kernel

private theorem r1x17 : EmptyBand pivot1 246 248 := by
  apply band_ok; decide +kernel

private theorem r1x18 : EmptyBand pivot1 248 251 := by
  apply band_ok; decide +kernel

private theorem r1x19 : EmptyBand pivot1 251 258 := by
  apply band_ok; decide +kernel

private theorem r1x20 : EmptyBand pivot1 258 264 := by
  apply band_ok; decide +kernel

private theorem r1x21 : EmptyBand pivot1 264 266 := by
  apply band_ok; decide +kernel

private theorem r1x22 : EmptyBand pivot1 266 270 := by
  apply band_ok; decide +kernel

private theorem r1x23 : EmptyBand pivot1 270 272 := by
  apply band_ok; decide +kernel

private theorem r1x24 : EmptyBand pivot1 272 273 := by
  apply band_ok; decide +kernel

private theorem r1x25 : EmptyBand pivot1 273 276 := by
  apply band_ok; decide +kernel

private theorem r1x26 : EmptyBand pivot1 276 282 := by
  apply band_ok; decide +kernel

private theorem r1x27 : EmptyBand pivot1 282 284 := by
  apply band_ok; decide +kernel

private theorem r1x28 : EmptyBand pivot1 284 288 := by
  apply band_ok; decide +kernel

private theorem r1x29 : EmptyBand pivot1 288 290 := by
  apply band_ok; decide +kernel

private theorem r1x30 : EmptyBand pivot1 290 294 := by
  apply band_ok; decide +kernel

private theorem r1x31 : EmptyBand pivot1 294 296 := by
  apply band_ok; decide +kernel

private theorem r1x32 : EmptyBand pivot1 296 297 := by
  apply band_ok; decide +kernel

private theorem r1x33 : EmptyBand pivot1 297 299 := by
  apply band_ok; decide +kernel

private theorem r1x34 : EmptyBand pivot1 299 302 := by
  apply band_ok; decide +kernel

private theorem r1x35 : EmptyBand pivot1 302 306 := by
  apply band_ok; decide +kernel

private theorem r1x36 : EmptyBand pivot1 306 308 := by
  apply band_ok; decide +kernel

private theorem r1x37 : EmptyBand pivot1 308 312 := by
  apply band_ok; decide +kernel

private theorem r1x38 : EmptyBand pivot1 312 314 := by
  apply band_ok; decide +kernel

private theorem r1x39y0 : EmptyStrip pivot1 314 0 246 := by
  apply strip_ok; decide +kernel
private theorem r1x39y1 : EmptyStrip pivot1 314 246 315 := by
  apply strip_ok; decide +kernel
private theorem r1x39 : EmptyBand pivot1 314 315 :=
  EmptyBand.single (EmptyStrip.join r1x39y0 r1x39y1)

private theorem r1x40 : EmptyBand pivot1 315 318 := by
  apply band_ok; decide +kernel

private theorem r1x41 : EmptyBand pivot1 318 320 := by
  apply band_ok; decide +kernel

private theorem r1x42y0 : EmptyStrip pivot1 320 0 127 := by
  apply strip_ok; decide +kernel
private theorem r1x42y1 : EmptyStrip pivot1 320 127 222 := by
  apply strip_ok; decide +kernel
private theorem r1x42y2 : EmptyStrip pivot1 320 222 320 := by
  apply strip_ok; decide +kernel
private theorem r1x42y3 : EmptyStrip pivot1 320 320 321 := by
  apply strip_ok; decide +kernel
private theorem r1x42 : EmptyBand pivot1 320 321 :=
  EmptyBand.single (EmptyStrip.join (EmptyStrip.join r1x42y0 r1x42y1) (EmptyStrip.join r1x42y2 r1x42y3))

theorem exclusion1 : EmptyBand 0x4000300050000030004030000000000 0 321 :=
  (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r1x0 r1x1) (EmptyBand.join r1x2 (EmptyBand.join r1x3 r1x4)))
    (EmptyBand.join (EmptyBand.join r1x5 r1x6) (EmptyBand.join r1x7 (EmptyBand.join r1x8 r1x9))))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r1x10 r1x11) (EmptyBand.join r1x12 (EmptyBand.join r1x13 r1x14)))
    (EmptyBand.join (EmptyBand.join r1x15 (EmptyBand.join r1x16 r1x17)) (EmptyBand.join r1x18 (EmptyBand.join r1x19 r1x20)))))
    (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join r1x21 r1x22) (EmptyBand.join r1x23 (EmptyBand.join r1x24 r1x25)))
    (EmptyBand.join (EmptyBand.join r1x26 (EmptyBand.join r1x27 r1x28)) (EmptyBand.join r1x29 (EmptyBand.join r1x30 r1x31))))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r1x32 r1x33) (EmptyBand.join r1x34 (EmptyBand.join r1x35 r1x36)))
    (EmptyBand.join (EmptyBand.join r1x37 (EmptyBand.join r1x38 r1x39)) (EmptyBand.join r1x40 (EmptyBand.join r1x41 r1x42))))))

end Ternary.Quill
