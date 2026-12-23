import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot3 : Nat := 0x4030000050000030004030000000000

private theorem r3x0 : EmptyBand pivot3 0 105 := by
  apply band_ok; decide +kernel

private theorem r3x1 : EmptyBand pivot3 105 128 := by
  apply band_ok; decide +kernel

private theorem r3x2 : EmptyBand pivot3 128 144 := by
  apply band_ok; decide +kernel

private theorem r3x3 : EmptyBand pivot3 144 162 := by
  apply band_ok; decide +kernel

private theorem r3x4 : EmptyBand pivot3 162 176 := by
  apply band_ok; decide +kernel

private theorem r3x5 : EmptyBand pivot3 176 177 := by
  apply band_ok; decide +kernel

private theorem r3x6 : EmptyBand pivot3 177 193 := by
  apply band_ok; decide +kernel

private theorem r3x7 : EmptyBand pivot3 193 200 := by
  apply band_ok; decide +kernel

private theorem r3x8 : EmptyBand pivot3 200 205 := by
  apply band_ok; decide +kernel

private theorem r3x9 : EmptyBand pivot3 205 218 := by
  apply band_ok; decide +kernel

private theorem r3x10 : EmptyBand pivot3 218 225 := by
  apply band_ok; decide +kernel

private theorem r3x11 : EmptyBand pivot3 225 236 := by
  apply band_ok; decide +kernel

private theorem r3x12 : EmptyBand pivot3 236 240 := by
  apply band_ok; decide +kernel

private theorem r3x13 : EmptyBand pivot3 240 246 := by
  apply band_ok; decide +kernel

private theorem r3x14 : EmptyBand pivot3 246 255 := by
  apply band_ok; decide +kernel

private theorem r3x15 : EmptyBand pivot3 255 264 := by
  apply band_ok; decide +kernel

private theorem r3x16 : EmptyBand pivot3 264 266 := by
  apply band_ok; decide +kernel

private theorem r3x17 : EmptyBand pivot3 266 270 := by
  apply band_ok; decide +kernel

private theorem r3x18 : EmptyBand pivot3 270 272 := by
  apply band_ok; decide +kernel

private theorem r3x19 : EmptyBand pivot3 272 273 := by
  apply band_ok; decide +kernel

theorem exclusion3 : EmptyBand 0x4030000050000030004030000000000 0 273 :=
  (EmptyBand.join (EmptyBand.join
    (EmptyBand.join (EmptyBand.join r3x0 r3x1) (EmptyBand.join r3x2 (EmptyBand.join r3x3 r3x4)))
    (EmptyBand.join (EmptyBand.join r3x5 r3x6) (EmptyBand.join r3x7 (EmptyBand.join r3x8 r3x9))))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r3x10 r3x11) (EmptyBand.join r3x12 (EmptyBand.join r3x13 r3x14)))
    (EmptyBand.join (EmptyBand.join r3x15 r3x16) (EmptyBand.join r3x17 (EmptyBand.join r3x18 r3x19)))))

end Ternary.Quill
