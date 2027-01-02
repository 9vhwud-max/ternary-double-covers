import Ternary.OrchidWitnessRoof

/-! Two short sections require a common test payment. -/
namespace Ternary.OrchidTest
open Cycle Lift
set_option maxHeartbeats 21710000
set_option maxRecDepth 21716

open Lower Chart
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineRail NerineTwo NerineWide OleariaFace OleariaShare OleariaScope
variable {α : Type} {X Y Z U V W : List α} {x y z : α}
variable {p q s t : α → Bool} {P : List (α → Bool)}
variable {C : List (Col α)} {c A B : Col α} {d k n : Nat}
variable {i j a b e f : Fin 3}
open OrchidSilence
open OrchidUnit
open OrchidWitness
def Short (C : List (Col α)) (X Y : List α) :=
  Block 2 C X Y ∧ Y.length=2^C.length

def Allow (C : List (Col α)) (Y V : List α) (n : Nat) :=
  ∀ p∈special C, (Y.filter p).length+(V.filter p).length≤2^C.length+n

theorem need (h : Short C X Y) (g : Short C U V) (b : Allow C Y V n)
    (r : 3*X.length<2*2^C.length) (l : U.length<2^C.length) :
    2^C.length≤2*n := by
  obtain ⟨p,v,a⟩ := forced h.1 h.2 r
  have t := many g.1 l g.2 v
  have w := b _ v
  omega

end Ternary.OrchidTest
