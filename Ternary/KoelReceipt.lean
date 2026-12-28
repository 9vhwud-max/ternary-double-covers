import Ternary.KoelGrant

/-! Joint layer inequalities in the three possible positions of the distinguished coordinate. -/
namespace Ternary.Koel
open Lower Chart
set_option maxHeartbeats 2930000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
theorem receipt {c a b e r s t : Nat} {x y z : Note}
    (hx : ValidNote c x) (hy : ValidNote c y) (hz : ValidNote c z)
    (w : c=0 → Boost x ∨ Boost y ∨ Boost z)
    (ha : Grant y z a r) (hb : Grant z x b s) (he : Grant x y e t) :
    Receipt c x y z (fee a r) (fee b s) (fee e t) := by
  obtain ⟨i,u,v,q,hi,m,l,ux,vy,qz,ch⟩ := certified hx hy hz w
  have n : baseFees i u v q≤baseFees c x y z := by
    have := ux.2.2.2.1;have := vy.2.2.2.1;have := qz.2.2.2.1
    unfold baseFees lineFee;omega
  have A (o) (v' : o≤3) := meet_price ha hy hz vy qz v'
  have B (o) (v' : o≤3) := meet_price hb hz hx qz ux v'
  have C (o) (v' : o≤3) := meet_price he hx hy ux vy v'
  unfold Test at ch
  dsimp only at ch
  rw [ux.2.2.1,vy.2.2.1,qz.2.2.1,m] at ch
  constructor
  · have := A 3 (by decide);have := B 3 (by decide);have := C 3 (by decide)
    have := ch.1;omega
  · have := A 0 (by decide);have := B 0 (by decide);have := C 1 (by decide)
    have := ch.2.1;omega
  intro h
  have := A 2 (by decide);have := B 2 (by decide);have := C 2 (by decide)
  have := ch.2.2 (l h);omega

end Ternary.Koel
