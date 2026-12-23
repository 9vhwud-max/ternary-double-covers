import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot18 : Nat := 0x4000400040004000004000000000002

private theorem r18x0 : EmptyBand pivot18 0 2 := by
  apply band_ok; decide +kernel

private theorem r18x1y0 : EmptyStrip pivot18 2 0 2 := by
  apply strip_ok; decide +kernel
private theorem r18x1y1 : EmptyStrip pivot18 2 2 3 := by
  apply strip_ok; decide +kernel
private theorem r18x1 : EmptyBand pivot18 2 3 :=
  EmptyBand.single (EmptyStrip.join r18x1y0 r18x1y1)

private theorem r18x2 : EmptyBand pivot18 3 21 := by
  apply band_ok; decide +kernel

theorem exclusion18 : EmptyBand 0x4000400040004000004000000000002 0 21 :=
  (EmptyBand.join r18x0 (EmptyBand.join r18x1 r18x2))

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot19 : Nat := 0x5000003000303030500000000000000

private theorem r19x0 : EmptyBand pivot19 0 15 := by
  apply band_ok; decide +kernel

theorem exclusion19 : EmptyBand 0x5000003000303030500000000000000 0 15 :=
  r19x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot20 : Nat := 0x5000000000000090800000000000000

private theorem r20x0 : EmptyBand pivot20 0 11 := by
  apply band_ok; decide +kernel

theorem exclusion20 : EmptyBand 0x5000000000000090800000000000000 0 11 :=
  r20x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot21 : Nat := 0x6000000000000080600000000000002

private theorem r21x0 : EmptyBand pivot21 0 7 := by
  apply band_ok; decide +kernel

theorem exclusion21 : EmptyBand 0x6000000000000080600000000000002 0 7 :=
  r21x0

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot22 : Nat := 0x4020200020004000204000000000002

private theorem r22x0 : EmptyBand pivot22 0 2 := by
  apply band_ok; decide +kernel

private theorem r22x1y0 : EmptyStrip pivot22 2 0 2 := by
  apply strip_ok; decide +kernel
private theorem r22x1y1 : EmptyStrip pivot22 2 2 3 := by
  apply strip_ok; decide +kernel
private theorem r22x1 : EmptyBand pivot22 2 3 :=
  EmptyBand.single (EmptyStrip.join r22x1y0 r22x1y1)

theorem exclusion22 : EmptyBand 0x4020200020004000204000000000002 0 3 :=
  (EmptyBand.join r22x0 r22x1)

end Ternary.Quill
