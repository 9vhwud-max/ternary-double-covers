import Ternary.NettleFirst

/-! Kernel checks at fixed histograms (group 2 of 5). -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 8600000
set_option maxRecDepth 4096

theorem scan_0_3_8_5_6 : scan 0 3 8 5 6 = true := by decide +kernel

theorem scan_0_3_9_2_8 : scan 0 3 9 2 8 = true := by decide +kernel

end Ternary.Nettle
