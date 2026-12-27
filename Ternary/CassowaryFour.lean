import Ternary.CassowaryTwin

/-! Low-mass triples: (0,4,4). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem cube_044 : check3 0 4 4=true := by decide +kernel

end Ternary.Cassowary
