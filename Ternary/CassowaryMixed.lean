import Ternary.CassowaryUnit

/-! Low-mass triples: (1,2,2), (1,2,3), (1,2,4), (1,2,5). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem cube_122 : check3 1 2 2=true := by decide +kernel
theorem cube_123 : check3 1 2 3=true := by decide +kernel
theorem cube_124 : check3 1 2 4=true := by decide +kernel
theorem cube_125 : check3 1 2 5=true := by decide +kernel

end Ternary.Cassowary
