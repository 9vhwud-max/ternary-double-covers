import Ternary.TraceBandThird

/-! A line already shared at two letters is unoccupied at the third. -/
namespace Ternary.TracePair
open Cycle Lift
set_option maxHeartbeats 10180000
set_option maxRecDepth 10186

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
theorem blank (d : Thin w) (u : i≠j) (b : Hit (w i) x) (c : Hit (w j) x)
    (y : Pt n) (s : Hit (w i) y) (r : Hit (w j) y)
    (v : x t≠y t) (e : ∀ o, o≠t → x o=y o) :
    ¬Hit (w k) (TraceLine.set x t (w i t)) := by
  intro m
  have a : w i t≠w k t := by simpa using m t
  have f : w i t=w j t := by
    apply TraceCross.exclude (a:=x t) (b:=y t) (c:=w j t) ⟨v,c t,r t⟩
    · exact Ne.symm (b t)
    exact Ne.symm (s t)
  have n : k≠i := by intro z; subst k; exact a rfl
  have h : k≠j := by intro z; subst k; exact a f
  have m' : Hit (w k) (TraceLine.set y t (w i t)) := by
    have j' : TraceLine.set y t (w i t)=TraceLine.set x t (w i t) := by
      funext o
      by_cases g : o=t
      · subst o; simp
      rw [there g,there g,e o g]
    rw [j']; exact m
  exact v ((TraceBand.atMost d u b c n h m).symm.trans
    (TraceBand.atMost d u s r n h m'))

end Ternary.TracePair
