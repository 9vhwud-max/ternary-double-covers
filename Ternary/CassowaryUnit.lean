import Ternary.CassowaryFour

/-! Low-mass triples: (1,1,1), (1,1,2), (1,1,3), (1,1,4), (1,1,5), (1,1,6). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem cube_111 : check3 1 1 1=true := by decide +kernel
theorem cube_112 : check3 1 1 2=true := by decide +kernel
theorem cube_113 : check3 1 1 3=true := by decide +kernel
theorem cube_114 : check3 1 1 4=true := by decide +kernel
theorem cube_115 : check3 1 1 5=true := by decide +kernel
theorem cube_116 : check3 1 1 6=true := by decide +kernel

end Ternary.Cassowary
