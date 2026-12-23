import Ternary.NettleFourth

/-! Kernel checks at fixed histograms (group 5 of 5). -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 8600000
set_option maxRecDepth 4096

theorem scan_2_0_9_5_6 : scan 2 0 9 5 6 = true := by decide +kernel

theorem scan_2_0_10_3_7 : scan 2 0 10 3 7 = true := by decide +kernel

theorem scan_2_2_4_8_6 : scan 2 2 4 8 6 = true := by decide +kernel

end Ternary.Nettle
