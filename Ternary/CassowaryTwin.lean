import Ternary.CassowaryZero

/-! Low-mass triples: (0,2,2), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,3), (0,3,4), (0,3,5). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem cube_022 : check3 0 2 2=true := by decide +kernel
theorem cube_023 : check3 0 2 3=true := by decide +kernel
theorem cube_024 : check3 0 2 4=true := by decide +kernel
theorem cube_025 : check3 0 2 5=true := by decide +kernel
theorem cube_026 : check3 0 2 6=true := by decide +kernel
theorem cube_033 : check3 0 3 3=true := by decide +kernel
theorem cube_034 : check3 0 3 4=true := by decide +kernel
theorem cube_035 : check3 0 3 5=true := by decide +kernel

end Ternary.Cassowary
