import Ternary.NettleTest

/-! Kernel checks at fixed histograms (group 1 of 5). -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 8600000
set_option maxRecDepth 4096

theorem scan_0_3_6_7_6 : scan 0 3 6 7 6 = true := by decide +kernel

theorem scan_0_3_6_8_5 : scan 0 3 6 8 5 = true := by decide +kernel

theorem scan_0_3_6_9_4 : scan 0 3 6 9 4 = true := by decide +kernel

theorem scan_0_3_7_5_7 : scan 0 3 7 5 7 = true := by decide +kernel

theorem scan_0_3_7_6_6 : scan 0 3 7 6 6 = true := by decide +kernel

theorem scan_0_3_8_4_7 : scan 0 3 8 4 7 = true := by decide +kernel

end Ternary.Nettle
