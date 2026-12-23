import Ternary.NettleThird

/-! Kernel checks at fixed histograms (group 4 of 5). -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 8600000
set_option maxRecDepth 4096

theorem scan_0_5_4_6_7 : scan 0 5 4 6 7 = true := by decide +kernel

theorem scan_2_0_8_6_6 : scan 2 0 8 6 6 = true := by decide +kernel

theorem scan_2_0_8_7_5 : scan 2 0 8 7 5 = true := by decide +kernel

theorem scan_2_0_9_4_7 : scan 2 0 9 4 7 = true := by decide +kernel

end Ternary.Nettle
