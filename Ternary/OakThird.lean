import Ternary.OakSecond

/-! The remaining zero- and one-rank pairs. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 7800000
set_option maxRecDepth 4096

theorem run_2_2 : strip 2 2 = true := by decide +kernel

theorem run_2_4 : strip 2 4 = true := by decide +kernel

theorem run_2_6 : strip 2 6 = true := by decide +kernel

theorem run_4_1 : strip 4 1 = true := by decide +kernel

theorem run_4_3 : strip 4 3 = true := by decide +kernel

theorem run_6_0 : strip 6 0 = true := by decide +kernel

end Ternary.Oak
