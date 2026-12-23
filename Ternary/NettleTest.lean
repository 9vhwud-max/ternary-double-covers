import Ternary.NettleLoop

/-! The narrowest and the most expensive low-rank bands. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 12800000
set_option maxRecDepth 4096

theorem scan_0_3_6_6_7 : scan 0 3 6 6 7 = true := by decide +kernel

theorem scan_0_3_7_7_5 : scan 0 3 7 7 5 = true := by decide +kernel

end Ternary.Nettle
