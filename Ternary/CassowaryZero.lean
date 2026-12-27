import Ternary.CassowaryAudit

/-! Low-mass triples: (0,0,0), (0,0,1), (0,0,2), (0,0,3), (0,0,4), (0,0,5), (0,0,6), (0,0,7), (0,0,8), (0,1,1), (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,1,7). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem cube_000 : check3 0 0 0=true := by decide +kernel
theorem cube_001 : check3 0 0 1=true := by decide +kernel
theorem cube_002 : check3 0 0 2=true := by decide +kernel
theorem cube_003 : check3 0 0 3=true := by decide +kernel
theorem cube_004 : check3 0 0 4=true := by decide +kernel
theorem cube_005 : check3 0 0 5=true := by decide +kernel
theorem cube_006 : check3 0 0 6=true := by decide +kernel
theorem cube_007 : check3 0 0 7=true := by decide +kernel
theorem cube_008 : check3 0 0 8=true := by decide +kernel
theorem cube_011 : check3 0 1 1=true := by decide +kernel
theorem cube_012 : check3 0 1 2=true := by decide +kernel
theorem cube_013 : check3 0 1 3=true := by decide +kernel
theorem cube_014 : check3 0 1 4=true := by decide +kernel
theorem cube_015 : check3 0 1 5=true := by decide +kernel
theorem cube_016 : check3 0 1 6=true := by decide +kernel
theorem cube_017 : check3 0 1 7=true := by decide +kernel

end Ternary.Cassowary
