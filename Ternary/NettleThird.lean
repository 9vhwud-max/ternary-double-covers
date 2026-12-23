import Ternary.NettleSecond

/-! Kernel checks at fixed histograms (group 3 of 5). -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 8600000
set_option maxRecDepth 4096

theorem scan_0_3_9_3_7 : scan 0 3 9 3 7 = true := by decide +kernel

theorem scan_0_3_10_1_8 : scan 0 3 10 1 8 = true := by decide +kernel

theorem scan_0_5_2_9_6 : scan 0 5 2 9 6 = true := by decide +kernel

theorem scan_0_5_2_10_5 : scan 0 5 2 10 5 = true := by decide +kernel

theorem scan_0_5_3_8_6 : scan 0 5 3 8 6 = true := by decide +kernel

end Ternary.Nettle
