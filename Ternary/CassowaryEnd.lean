import Ternary.CassowaryCorner

/-! Low-mass triples: (2,3,3). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem cube_233 : check3 2 3 3=true := by decide +kernel

end Ternary.Cassowary
