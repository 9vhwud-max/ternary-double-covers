import Ternary.CassowaryTriple

/-! Low-mass triples: (2,2,4). -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
set_option maxHeartbeats 164000000

theorem core_224 : branch 0 2 2 4=true := by decide +kernel

theorem fringe_224 :
    ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat).all
      (fun s => branch s 2 2 4)=true := by decide +kernel

theorem cube_224 : check3 2 2 4=true := by
  unfold check3
  rw [show List.range 16=0::[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,
    List.all_cons,core_224,fringe_224]
  rfl

end Ternary.Cassowary
