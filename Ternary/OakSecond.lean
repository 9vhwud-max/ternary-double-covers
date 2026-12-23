import Ternary.OakFirst

/-! The edge split for zero rank-one supports, with two rank-zero boxes. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 7800000
set_option maxRecDepth 4096

theorem run_2_0 : strip 2 0 = true := by decide +kernel

end Ternary.Oak
