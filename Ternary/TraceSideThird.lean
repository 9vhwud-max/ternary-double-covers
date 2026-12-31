import Ternary.TraceSideEntry

/-! A marked shared face forces a third participant. -/
namespace Ternary.TraceSide
open Cycle Lift
set_option maxHeartbeats 10210000
set_option maxRecDepth 10216

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
open TraceSeal (Tri Patch)
theorem third (d : Thin w) (p : Even F) (s : Inside w F) (u : i≠j)
    (a : Hit (w i) x) (b : Hit (w j) x) (z : w i t≠w j t)
    (c : F x=true) :
    ∃ l, w l t=x t ∧ ∀ o, o≠t → x o≠w l o := by
  have h := TraceLine.every p x t (a:=x t) (b:=w i t) (c:=w j t) ⟨a t,b t,z⟩
  rw [TraceLine.stay,c] at h
  have e := (show ∀ r q : Bool, (true ^^ r ^^ q)=false → r=true ∨ q=true by decide) _ _ h
  rcases e with r|r
  · exact added d s (Ne.symm u) b a z r
  exact added d s u a b (Ne.symm z) r

end Ternary.TraceSide
