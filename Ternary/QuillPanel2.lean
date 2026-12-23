import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot2 : Nat := 0x4000400040000030004030000000000

private theorem r2x0 : EmptyBand pivot2 0 78 := by
  apply band_ok; decide +kernel

private theorem r2x1 : EmptyBand pivot2 78 120 := by
  apply band_ok; decide +kernel

private theorem r2x2 : EmptyBand pivot2 120 128 := by
  apply band_ok; decide +kernel

private theorem r2x3 : EmptyBand pivot2 128 150 := by
  apply band_ok; decide +kernel

private theorem r2x4 : EmptyBand pivot2 150 164 := by
  apply band_ok; decide +kernel

private theorem r2x5 : EmptyBand pivot2 164 170 := by
  apply band_ok; decide +kernel

private theorem r2x6 : EmptyBand pivot2 170 174 := by
  apply band_ok; decide +kernel

private theorem r2x7 : EmptyBand pivot2 174 183 := by
  apply band_ok; decide +kernel

private theorem r2x8 : EmptyBand pivot2 183 198 := by
  apply band_ok; decide +kernel

private theorem r2x9 : EmptyBand pivot2 198 201 := by
  apply band_ok; decide +kernel

private theorem r2x10 : EmptyBand pivot2 201 213 := by
  apply band_ok; decide +kernel

private theorem r2x11 : EmptyBand pivot2 213 219 := by
  apply band_ok; decide +kernel

private theorem r2x12 : EmptyBand pivot2 219 222 := by
  apply band_ok; decide +kernel

private theorem r2x13 : EmptyBand pivot2 222 224 := by
  apply band_ok; decide +kernel

private theorem r2x14 : EmptyBand pivot2 224 226 := by
  apply band_ok; decide +kernel

private theorem r2x15 : EmptyBand pivot2 226 232 := by
  apply band_ok; decide +kernel

private theorem r2x16 : EmptyBand pivot2 232 236 := by
  apply band_ok; decide +kernel

private theorem r2x17 : EmptyBand pivot2 236 240 := by
  apply band_ok; decide +kernel

private theorem r2x18 : EmptyBand pivot2 240 243 := by
  apply band_ok; decide +kernel

private theorem r2x19 : EmptyBand pivot2 243 246 := by
  apply band_ok; decide +kernel

private theorem r2x20 : EmptyBand pivot2 246 247 := by
  apply band_ok; decide +kernel

private theorem r2x21 : EmptyBand pivot2 247 251 := by
  apply band_ok; decide +kernel

private theorem r2x22 : EmptyBand pivot2 251 258 := by
  apply band_ok; decide +kernel

private theorem r2x23 : EmptyBand pivot2 258 261 := by
  apply band_ok; decide +kernel

private theorem r2x24 : EmptyBand pivot2 261 269 := by
  apply band_ok; decide +kernel

private theorem r2x25 : EmptyBand pivot2 269 272 := by
  apply band_ok; decide +kernel

private theorem r2x26 : EmptyBand pivot2 272 273 := by
  apply band_ok; decide +kernel

private theorem r2x27 : EmptyBand pivot2 273 274 := by
  apply band_ok; decide +kernel

private theorem r2x28 : EmptyBand pivot2 274 279 := by
  apply band_ok; decide +kernel

private theorem r2x29 : EmptyBand pivot2 279 282 := by
  apply band_ok; decide +kernel

private theorem r2x30 : EmptyBand pivot2 282 284 := by
  apply band_ok; decide +kernel

private theorem r2x31y0 : EmptyStrip pivot2 284 0 246 := by
  apply strip_ok; decide +kernel
private theorem r2x31y1 : EmptyStrip pivot2 284 246 270 := by
  apply strip_ok; decide +kernel
private theorem r2x31y2 : EmptyStrip pivot2 284 270 285 := by
  apply strip_ok; decide +kernel
private theorem r2x31 : EmptyBand pivot2 284 285 :=
  EmptyBand.single (EmptyStrip.join r2x31y0 (EmptyStrip.join r2x31y1 r2x31y2))

private theorem r2x32 : EmptyBand pivot2 285 288 := by
  apply band_ok; decide +kernel

private theorem r2x33y0 : EmptyStrip pivot2 288 0 234 := by
  apply strip_ok; decide +kernel
private theorem r2x33y1 : EmptyStrip pivot2 288 234 258 := by
  apply strip_ok; decide +kernel
private theorem r2x33y2 : EmptyStrip pivot2 288 258 284 := by
  apply strip_ok; decide +kernel
private theorem r2x33y3 : EmptyStrip pivot2 288 284 289 := by
  apply strip_ok; decide +kernel
private theorem r2x33 : EmptyBand pivot2 288 289 :=
  EmptyBand.single (EmptyStrip.join (EmptyStrip.join r2x33y0 r2x33y1) (EmptyStrip.join r2x33y2 r2x33y3))

private theorem r2x34 : EmptyBand pivot2 289 294 := by
  apply band_ok; decide +kernel

private theorem r2x35y0 : EmptyStrip pivot2 294 0 213 := by
  apply strip_ok; decide +kernel
private theorem r2x35y1 : EmptyStrip pivot2 294 213 293 := by
  apply strip_ok; decide +kernel
private theorem r2x35y2 : EmptyStrip pivot2 294 293 295 := by
  apply strip_ok; decide +kernel
private theorem r2x35 : EmptyBand pivot2 294 295 :=
  EmptyBand.single (EmptyStrip.join r2x35y0 (EmptyStrip.join r2x35y1 r2x35y2))

private theorem r2x36 : EmptyBand pivot2 295 296 := by
  apply band_ok; decide +kernel

private theorem r2x37y0 : EmptyStrip pivot2 296 0 222 := by
  apply strip_ok; decide +kernel
private theorem r2x37y1 : EmptyStrip pivot2 296 222 297 := by
  apply strip_ok; decide +kernel
private theorem r2x37 : EmptyBand pivot2 296 297 :=
  EmptyBand.single (EmptyStrip.join r2x37y0 r2x37y1)

theorem exclusion2 : EmptyBand 0x4000400040000030004030000000000 0 297 :=
  (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r2x0 r2x1) (EmptyBand.join r2x2 r2x3))
    (EmptyBand.join (EmptyBand.join r2x4 r2x5) (EmptyBand.join r2x6 (EmptyBand.join r2x7 r2x8))))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r2x9 r2x10) (EmptyBand.join r2x11 (EmptyBand.join r2x12 r2x13)))
    (EmptyBand.join (EmptyBand.join r2x14 r2x15) (EmptyBand.join r2x16 (EmptyBand.join r2x17 r2x18)))))
    (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join r2x19 r2x20) (EmptyBand.join r2x21 r2x22))
    (EmptyBand.join (EmptyBand.join r2x23 r2x24) (EmptyBand.join r2x25 (EmptyBand.join r2x26 r2x27))))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r2x28 r2x29) (EmptyBand.join r2x30 (EmptyBand.join r2x31 r2x32)))
    (EmptyBand.join (EmptyBand.join r2x33 r2x34) (EmptyBand.join r2x35 (EmptyBand.join r2x36 r2x37))))))

end Ternary.Quill
