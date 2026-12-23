import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot12 : Nat := 0x5000003050000030003030000000000

private theorem r12x0 : EmptyBand pivot12 0 93 := by
  apply band_ok; decide +kernel

theorem exclusion12 : EmptyBand 0x5000003050000030003030000000000 0 93 :=
  r12x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot13 : Nat := 0x5030302000000030000000204000000

private theorem r13x0 : EmptyBand pivot13 0 81 := by
  apply band_ok; decide +kernel

theorem exclusion13 : EmptyBand 0x5030302000000030000000204000000 0 81 :=
  r13x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot14 : Nat := 0x5000001010101070600000000000000

private theorem r14x0 : EmptyBand pivot14 0 69 := by
  apply band_ok; decide +kernel

theorem exclusion14 : EmptyBand 0x5000001010101070600000000000000 0 69 :=
  r14x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot15 : Nat := 0x5000000020000090600000000000000

private theorem r15x0 : EmptyBand pivot15 0 57 := by
  apply band_ok; decide +kernel

theorem exclusion15 : EmptyBand 0x5000000020000090600000000000000 0 57 :=
  r15x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot16 : Nat := 0x6000000000000090502000000000000

private theorem r16x0 : EmptyBand pivot16 0 45 := by
  apply band_ok; decide +kernel

theorem exclusion16 : EmptyBand 0x6000000000000090502000000000000 0 45 :=
  r16x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot17 : Nat := 0x5000004000303000500000000000002

private theorem r17x0 : EmptyBand pivot17 0 30 := by
  apply band_ok; decide +kernel

private theorem r17x1 : EmptyBand pivot17 30 33 := by
  apply band_ok; decide +kernel

theorem exclusion17 : EmptyBand 0x5000004000303000500000000000002 0 33 :=
  (EmptyBand.join r17x0 r17x1)

end Ternary.Quill
