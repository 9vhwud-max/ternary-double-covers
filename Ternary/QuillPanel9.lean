import Ternary.QuillScan

namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxRecDepth 14000
set_option maxHeartbeats 90000000

/-! The row cuts are contiguous; the join lemmas check both endpoints. -/
private def pivot9 : Nat := 0x4000200020003030404000000000000

private theorem r9x0 : EmptyBand pivot9 0 2 := by
  apply band_ok; decide +kernel

private theorem r9x1 : EmptyBand pivot9 2 16 := by
  apply band_ok; decide +kernel

private theorem r9x2 : EmptyBand pivot9 16 56 := by
  apply band_ok; decide +kernel

private theorem r9x3 : EmptyBand pivot9 56 79 := by
  apply band_ok; decide +kernel

private theorem r9x4 : EmptyBand pivot9 79 104 := by
  apply band_ok; decide +kernel

private theorem r9x5 : EmptyBand pivot9 104 116 := by
  apply band_ok; decide +kernel

private theorem r9x6 : EmptyBand pivot9 116 117 := by
  apply band_ok; decide +kernel

private theorem r9x7y0 : EmptyStrip pivot9 117 0 93 := by
  apply strip_ok; decide +kernel
private theorem r9x7y1 : EmptyStrip pivot9 117 93 104 := by
  apply strip_ok; decide +kernel
private theorem r9x7y2 : EmptyStrip pivot9 117 104 112 := by
  apply strip_ok; decide +kernel
private theorem r9x7y3 : EmptyStrip pivot9 117 112 118 := by
  apply strip_ok; decide +kernel
private theorem r9x7 : EmptyBand pivot9 117 118 :=
  EmptyBand.single (EmptyStrip.join (EmptyStrip.join r9x7y0 r9x7y1) (EmptyStrip.join r9x7y2 r9x7y3))

private theorem r9x8 : EmptyBand pivot9 118 121 := by
  apply band_ok; decide +kernel

private theorem r9x9 : EmptyBand pivot9 121 123 := by
  apply band_ok; decide +kernel

private theorem r9x10 : EmptyBand pivot9 123 124 := by
  apply band_ok; decide +kernel

private theorem r9x11 : EmptyBand pivot9 124 125 := by
  apply band_ok; decide +kernel

private theorem r9x12 : EmptyBand pivot9 125 126 := by
  apply band_ok; decide +kernel

private theorem r9x13 : EmptyBand pivot9 126 128 := by
  apply band_ok; decide +kernel

private theorem r9x14y0 : EmptyStrip pivot9 128 0 10 := by
  apply strip_ok; decide +kernel
private theorem r9x14y1 : EmptyStrip pivot9 128 10 26 := by
  apply strip_ok; decide +kernel
private theorem r9x14y2 : EmptyStrip pivot9 128 26 54 := by
  apply strip_ok; decide +kernel
private theorem r9x14y3 : EmptyStrip pivot9 128 54 87 := by
  apply strip_ok; decide +kernel
private theorem r9x14y4 : EmptyStrip pivot9 128 87 119 := by
  apply strip_ok; decide +kernel
private theorem r9x14y5 : EmptyStrip pivot9 128 119 125 := by
  apply strip_ok; decide +kernel
private theorem r9x14y6 : EmptyStrip pivot9 128 125 129 := by
  apply strip_ok; decide +kernel
private theorem r9x14 : EmptyBand pivot9 128 129 :=
  EmptyBand.single (EmptyStrip.join (EmptyStrip.join r9x14y0 (EmptyStrip.join r9x14y1 r9x14y2)) (EmptyStrip.join (EmptyStrip.join r9x14y3 r9x14y4) (EmptyStrip.join r9x14y5 r9x14y6)))

theorem exclusion9 : EmptyBand 0x4000200020003030404000000000000 0 129 :=
  (EmptyBand.join (EmptyBand.join (EmptyBand.join r9x0 (EmptyBand.join r9x1 r9x2))
    (EmptyBand.join (EmptyBand.join r9x3 r9x4) (EmptyBand.join r9x5 r9x6)))
    (EmptyBand.join (EmptyBand.join (EmptyBand.join r9x7 r9x8) (EmptyBand.join r9x9 r9x10))
    (EmptyBand.join (EmptyBand.join r9x11 r9x12) (EmptyBand.join r9x13 r9x14))))

end Ternary.Quill
