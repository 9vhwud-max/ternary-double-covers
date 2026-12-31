import Ternary.TracePairEmpty

/-! Constant values along a line of the intersection. -/
namespace Ternary.TracePair
open Cycle Lift
set_option maxHeartbeats 10180000
set_option maxRecDepth 10186

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
theorem edge (d : Thin w) (p : Even F) (s : Inside w F) (u : i≠j)
    (b : Hit (w i) x) (c : Hit (w j) x) (v : x t≠a)
    (m : a≠w i t) (q : a≠w j t) :
    F x=F (TraceLine.set x t a) := by
  have e : F (TraceLine.set x t (w i t))=false := by
    cases h : F (TraceLine.set x t (w i t)) with
    | false => rfl
    | true =>
      obtain ⟨l,_,_,f,_⟩ := s _ h
      exact False.elim (blank d u b c (TraceLine.set x t a) (TraceLine.turn b m)
        (TraceLine.turn c q) (t:=t) (by simpa using v) (fun o e => (there e).symm) f)
  have r := TraceLine.every p x t (a:=x t) (b:=a) (c:=w i t) ⟨v,b t,m⟩
  rw [TraceLine.stay,e] at r
  exact (show ∀ a b : Bool, (a ^^ b ^^ false)=false → a=b by decide) _ _ r

end Ternary.TracePair
