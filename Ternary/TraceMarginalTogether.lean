import Ternary.TraceMarginalIntersection

/-! If the two residuals leave no common gap, one has full rank. -/
namespace Ternary.TraceMarginal
open Cycle Lift
set_option maxHeartbeats 10740000
set_option maxRecDepth 10746

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceCount (sealedList correction)
open TraceSlot (owners)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {Y Z : List (Pt n)}
open TracePlane (row cost)
open TraceTwin (Joint)
open TraceOracle (refund)
open TraceExchange (units)
open TraceSlot (family)
open TracePoint (point)
open TraceVolume (Measures)
variable {P R : List (Box n)}
theorem noGap (h : All L) (k : All M)
    (g : Double (family w L++R)) (f : Double (family v M++P))
    {q z : Nat} (a : Measures R q) (b : Measures P z)
    (t : ∀ x, 0<tally R (point x)+tally P (point x)) :
    q=2^n ∨ z=2^n := by
  have u : ∀ x, tally R (point x)=0 → tally P (point x)=0 → x∈([] : List (Pt n)) := by
    intro x m n
    have r := t x
    omega
  have v := cross h k g f a b u
  have eq : (2^n-q+correction w L)*(2^n-z)=0 := Nat.eq_zero_of_le_zero v
  obtain ⟨D,_,x,_,rfl⟩ := a.1
  obtain ⟨B,_,y,_,rfl⟩ := b.1
  have l := TraceSpan.small x
  have r := TraceSpan.small y
  rcases Nat.mul_eq_zero.mp eq with c|c <;> omega

end Ternary.TraceMarginal
