import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot4 : Nat := 0x4040000040000030004030000000000

private theorem r4x0 : EmptyBand pivot4 0 82 := by
  apply band_ok; decide +kernel

private theorem r4x1 : EmptyBand pivot4 82 121 := by
  apply band_ok; decide +kernel

private theorem r4x2 : EmptyBand pivot4 121 135 := by
  apply band_ok; decide +kernel

private theorem r4x3 : EmptyBand pivot4 135 157 := by
  apply band_ok; decide +kernel

private theorem r4x4 : EmptyBand pivot4 157 174 := by
  apply band_ok; decide +kernel

private theorem r4x5 : EmptyBand pivot4 174 176 := by
  apply band_ok; decide +kernel

private theorem r4x6 : EmptyBand pivot4 176 177 := by
  apply band_ok; decide +kernel

private theorem r4x7 : EmptyBand pivot4 177 192 := by
  apply band_ok; decide +kernel

private theorem r4x8 : EmptyBand pivot4 192 200 := by
  apply band_ok; decide +kernel

private theorem r4x9 : EmptyBand pivot4 200 209 := by
  apply band_ok; decide +kernel

private theorem r4x10 : EmptyBand pivot4 209 212 := by
  apply band_ok; decide +kernel

private theorem r4x11 : EmptyBand pivot4 212 226 := by
  apply band_ok; decide +kernel

private theorem r4x12 : EmptyBand pivot4 226 236 := by
  apply band_ok; decide +kernel

private theorem r4x13 : EmptyBand pivot4 236 240 := by
  apply band_ok; decide +kernel

private theorem r4x14 : EmptyBand pivot4 240 242 := by
  apply band_ok; decide +kernel

private theorem r4x15 : EmptyBand pivot4 242 248 := by
  apply band_ok; decide +kernel

private theorem r4x16 : EmptyBand pivot4 248 249 := by
  apply band_ok; decide +kernel

theorem exclusion4 : EmptyBand 0x4040000040000030004030000000000 0 249 :=
  (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join r4x0 r4x1) (EmptyBand.join r4x2 r4x3))
    (EmptyBand.join (EmptyBand.join r4x4 r4x5) (EmptyBand.join r4x6 r4x7)))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r4x8 r4x9) (EmptyBand.join r4x10 r4x11))
    (EmptyBand.join (EmptyBand.join r4x12 r4x13) (EmptyBand.join r4x14 (EmptyBand.join r4x15 r4x16)))))

end Ternary.Quill
