import Ternary.OakBand

/-! Kernel checks on the two largest search families of rank-one type 3 and 5. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 7800000
set_option maxRecDepth 4096

theorem run_0_3 : strip 0 3 = true := by decide +kernel

theorem run_0_5 : strip 0 5 = true := by decide +kernel

theorem run_0_7 : strip 0 7 = true := by decide +kernel

end Ternary.Oak
