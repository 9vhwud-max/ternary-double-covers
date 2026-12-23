import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot5 : Nat := 0x5000002050000030004030000000000

private theorem r5x0 : EmptyBand pivot5 0 92 := by
  apply band_ok; decide +kernel

private theorem r5x1 : EmptyBand pivot5 92 126 := by
  apply band_ok; decide +kernel

private theorem r5x2 : EmptyBand pivot5 126 155 := by
  apply band_ok; decide +kernel

private theorem r5x3 : EmptyBand pivot5 155 171 := by
  apply band_ok; decide +kernel

private theorem r5x4 : EmptyBand pivot5 171 179 := by
  apply band_ok; decide +kernel

private theorem r5x5 : EmptyBand pivot5 179 198 := by
  apply band_ok; decide +kernel

private theorem r5x6 : EmptyBand pivot5 198 205 := by
  apply band_ok; decide +kernel

private theorem r5x7 : EmptyBand pivot5 205 215 := by
  apply band_ok; decide +kernel

private theorem r5x8 : EmptyBand pivot5 215 218 := by
  apply band_ok; decide +kernel

private theorem r5x9 : EmptyBand pivot5 218 219 := by
  apply band_ok; decide +kernel

private theorem r5x10 : EmptyBand pivot5 219 224 := by
  apply band_ok; decide +kernel

private theorem r5x11y0 : EmptyStrip pivot5 224 0 154 := by
  apply strip_ok; decide +kernel
private theorem r5x11y1 : EmptyStrip pivot5 224 154 225 := by
  apply strip_ok; decide +kernel
private theorem r5x11 : EmptyBand pivot5 224 225 :=
  EmptyBand.single (EmptyStrip.join r5x11y0 r5x11y1)

theorem exclusion5 : EmptyBand 0x5000002050000030004030000000000 0 225 :=
  (EmptyBand.join (EmptyBand.join (EmptyBand.join r5x0 (EmptyBand.join r5x1 r5x2)) (EmptyBand.join r5x3 (EmptyBand.join r5x4 r5x5)))
    (EmptyBand.join (EmptyBand.join r5x6 (EmptyBand.join r5x7 r5x8)) (EmptyBand.join r5x9 (EmptyBand.join r5x10 r5x11))))

end Ternary.Quill
