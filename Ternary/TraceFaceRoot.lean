import Ternary.TraceGateTriangle

/-! Every parity field on the double locus gives a cut on the occurrences. -/
namespace Ternary.TraceFace
open Cycle Lift
set_option maxHeartbeats 10250000
set_option maxRecDepth 10256

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
noncomputable def color (w : ι → Pt n) (F : Pt n → Bool) (r i : ι) := link w F i r

theorem root (w : ι → Pt n) (F : Pt n → Bool) (r : ι) : color w F r r=false :=
  TracePath.nil _ _ _

theorem recover (d : Thin w) (p : Even F) (s : Inside w F)
    (z : i≠j) (a : Hit (w i) x) (b : Hit (w j) x) (r : ι) :
    (color w F r i ^^ color w F r j)=F x := by
  have t := TraceGate.law d p s i j r
  rw [TraceMove.Law,TracePath.read d p s z a b] at t
  exact (show ∀ a b c : Bool, (a ^^ b ^^ c)=false → (b ^^ c)=a by decide) _ _ _ t

end Ternary.TraceFace
