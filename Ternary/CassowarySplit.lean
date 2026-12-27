import Ternary.CassowaryMixed

/-! Low-mass triples: (1,3,3), (1,3,4). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem cube_133 : check3 1 3 3=true := by decide +kernel
theorem cube_134 : check3 1 3 4=true := by decide +kernel

end Ternary.Cassowary
