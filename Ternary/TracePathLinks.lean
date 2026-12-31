import Ternary.TracePathFaces

/-! A symmetric edge label on any two distinct occurrences. -/
namespace Ternary.TracePath
open Cycle Lift
set_option maxHeartbeats 10190000
set_option maxRecDepth 10196

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open Classical in
noncomputable def link (w : ι → Pt n) (F : Pt n → Bool) (i j : ι) :=
  if i=j then false else F (TraceCross.joint (w i) (w j) (w i))

@[simp] theorem nil (w : ι → Pt n) (F : Pt n → Bool) (i : ι) :
    link w F i i=false := by simp [link]

theorem read (d : Thin w) (p : Even F) (s : Inside w F) (u : i≠j)
    (b : Hit (w i) x) (c : Hit (w j) x) : link w F i j=F x := by
  rw [link,ite_eq_right u]
  exact constant d p s u (TraceCross.left _ _ _) (TraceCross.right _ _ _) b c

theorem swap (d : Thin w) (p : Even F) (s : Inside w F) (i j : ι) :
    link w F i j=link w F j i := by
  by_cases u : i=j
  · rw [u]
  have b := TraceCross.left (w i) (w j) (w i)
  have c := TraceCross.right (w i) (w j) (w i)
  exact (read d p s u b c).trans (read d p s (Ne.symm u) c b).symm

end Ternary.TracePath
