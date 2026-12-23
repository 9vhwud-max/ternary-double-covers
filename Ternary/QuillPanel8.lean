import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot8 : Nat := 0x4040500000000030000000204000000

private theorem r8x0 : EmptyBand pivot8 0 99 := by
  apply band_ok; decide +kernel

private theorem r8x1 : EmptyBand pivot8 99 123 := by
  apply band_ok; decide +kernel

private theorem r8x2 : EmptyBand pivot8 123 143 := by
  apply band_ok; decide +kernel

private theorem r8x3 : EmptyBand pivot8 143 151 := by
  apply band_ok; decide +kernel

private theorem r8x4 : EmptyBand pivot8 151 153 := by
  apply band_ok; decide +kernel

theorem exclusion8 : EmptyBand 0x4040500000000030000000204000000 0 153 :=
  (EmptyBand.join (EmptyBand.join r8x0 r8x1) (EmptyBand.join r8x2 (EmptyBand.join r8x3 r8x4)))

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot10 : Nat := 0x4000400040003030004000000000000

private theorem r10x0 : EmptyBand pivot10 0 117 := by
  apply band_ok; decide +kernel

theorem exclusion10 : EmptyBand 0x4000400040003030004000000000000 0 117 :=
  r10x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot11 : Nat := 0x4040000000003030404000000000000

private theorem r11x0 : EmptyBand pivot11 0 85 := by
  apply band_ok; decide +kernel

private theorem r11x1 : EmptyBand pivot11 85 105 := by
  apply band_ok; decide +kernel

theorem exclusion11 : EmptyBand 0x4040000000003030404000000000000 0 105 :=
  (EmptyBand.join r11x0 r11x1)

end Ternary.Quill
