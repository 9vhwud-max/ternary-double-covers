import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot7 : Nat := 0x5000200030002030004030000000000

private theorem r7x0 : EmptyBand pivot7 0 102 := by
  apply band_ok; decide +kernel

private theorem r7x1 : EmptyBand pivot7 102 126 := by
  apply band_ok; decide +kernel

private theorem r7x2 : EmptyBand pivot7 126 150 := by
  apply band_ok; decide +kernel

private theorem r7x3 : EmptyBand pivot7 150 160 := by
  apply band_ok; decide +kernel

private theorem r7x4 : EmptyBand pivot7 160 168 := by
  apply band_ok; decide +kernel

private theorem r7x5 : EmptyBand pivot7 168 171 := by
  apply band_ok; decide +kernel

private theorem r7x6 : EmptyBand pivot7 171 176 := by
  apply band_ok; decide +kernel

private theorem r7x7y0 : EmptyStrip pivot7 176 0 121 := by
  apply strip_ok; decide +kernel
private theorem r7x7y1 : EmptyStrip pivot7 176 121 177 := by
  apply strip_ok; decide +kernel
private theorem r7x7 : EmptyBand pivot7 176 177 :=
  EmptyBand.single (EmptyStrip.join r7x7y0 r7x7y1)

theorem exclusion7 : EmptyBand 0x5000200030002030004030000000000 0 177 :=
  (EmptyBand.join (EmptyBand.join (EmptyBand.join r7x0 r7x1) (EmptyBand.join r7x2 r7x3))
    (EmptyBand.join (EmptyBand.join r7x4 r7x5) (EmptyBand.join r7x6 r7x7)))

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot6 : Nat := 0x5020000030200030004030000000000

private theorem r6x0 : EmptyBand pivot6 0 118 := by
  apply band_ok; decide +kernel

private theorem r6x1 : EmptyBand pivot6 118 134 := by
  apply band_ok; decide +kernel

private theorem r6x2 : EmptyBand pivot6 134 154 := by
  apply band_ok; decide +kernel

private theorem r6x3 : EmptyBand pivot6 154 166 := by
  apply band_ok; decide +kernel

private theorem r6x4 : EmptyBand pivot6 166 176 := by
  apply band_ok; decide +kernel

private theorem r6x5 : EmptyBand pivot6 176 177 := by
  apply band_ok; decide +kernel

private theorem r6x6y0 : EmptyStrip pivot6 177 0 134 := by
  apply strip_ok; decide +kernel
private theorem r6x6y1 : EmptyStrip pivot6 177 134 178 := by
  apply strip_ok; decide +kernel
private theorem r6x6 : EmptyBand pivot6 177 178 :=
  EmptyBand.single (EmptyStrip.join r6x6y0 r6x6y1)

private theorem r6x7 : EmptyBand pivot6 178 194 := by
  apply band_ok; decide +kernel

private theorem r6x8 : EmptyBand pivot6 194 200 := by
  apply band_ok; decide +kernel

private theorem r6x9 : EmptyBand pivot6 200 201 := by
  apply band_ok; decide +kernel

theorem exclusion6 : EmptyBand 0x5020000030200030004030000000000 0 201 :=
  (EmptyBand.join (EmptyBand.join (EmptyBand.join r6x0 r6x1) (EmptyBand.join r6x2 (EmptyBand.join r6x3 r6x4)))
    (EmptyBand.join (EmptyBand.join r6x5 r6x6) (EmptyBand.join r6x7 (EmptyBand.join r6x8 r6x9))))

end Ternary.Quill
