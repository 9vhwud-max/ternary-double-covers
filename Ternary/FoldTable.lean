import Ternary.FoldBase

namespace Ternary.FoldEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


open Active.Wheel

theorem tileCenter : ∀ j : Fin 5, field tiles j origin % 2 = 1 := by decide +kernel
theorem tileRays : ∀ i j : Fin 5,
    field tiles j (atCut i none) % 2 = if j=i then 1 else 0 := by decide +kernel

theorem tilt (i j : Fin 5) (u : Cut) :
    field tiles j (atCut i u) % 2 = field seed j (atCut i u) % 2 := by
  cases u with
  | none => revert i j;decide +kernel
  | some v => revert i j v;decide +kernel

theorem atMass (i : Fin 5) (u : Cut) : N (atCut i u) = if u=none then 0 else 2 := by
  cases u with
  | none => revert i;decide +kernel
  | some v => revert i v;decide +kernel

theorem atStar (i j : Fin 5) (u : Cut) (h : field seed j (atCut i u) % 2 = 1) :
    N (put (atCut i u) j none) = 0 := by
  cases u with
  | none => revert i j;decide +kernel
  | some v => revert i j v;decide +kernel

theorem nService (i : Fin 5) (u : Cut) :
    sumI (fun j => field seed j (atCut i u) % 2) =
      if u=none then 1 else if u=some 0 then 5 else 3 := by
  cases u with
  | none => revert i;decide +kernel
  | some v => revert i v;decide +kernel

theorem arcs : ∀ i, field seed (i+1) (atCut i (some 1)) % 2 = 1 ∧
    field seed (i+2) (atCut i (some 1)) % 2 = 1 := by decide +kernel

end Ternary.FoldEx
