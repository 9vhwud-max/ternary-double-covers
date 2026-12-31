import Ternary.SandwingPaint

/-! The frequency of a canonical box by the number of matches. -/
namespace Ternary.Sandwing
open Cycle Lift
set_option maxHeartbeats 6620000
set_option maxRecDepth 6626

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail
variable {d : Nat} {L : List Tile} {b : Tile} {x : Pt}

theorem side_swap (i : Hue) (u v : Side) (L : Tile) :
    (u::(List.replicate (x.count i) v ++ L)).Perm
      (List.replicate (x.count i) v ++ (u::L)) := by
  generalize x.count i = r
  induction r with
  | zero => exact List.Perm.refl _
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    exact (List.Perm.swap v u _).trans (ih.cons v)

theorem ordered (a : Hue) (x : Pt) :
    (paint a x).Perm (stem x.length a (x.count a)) := by
  induction x with
  | nil => exact List.Perm.refl _
  | cons i x ih =>
    change (paintSide a i :: paint a x).Perm (stem (x.length+1) a ((i::x).count a))
    apply (ih.cons _).trans
    have w := List.count_le_length (a:=a) (l:=x)
    by_cases q : i=a
    · subst i
      simp [stem,paintSide,List.replicate_succ]
    · simp only [stem,paintSide,ite_eq_right q]
      rw [show (i::x).count a = x.count a by simp [q],
        show x.length+1-x.count a=x.length-x.count a+1 by omega,
        List.replicate_succ]
      exact side_swap (x:=x) a _ _ _

theorem frequency (s : Symmetric L) (e : x.length=d) (a : Hue) :
    L.count (paint a x) = freq d L a (x.count a) := by
  subst d
  exact s _ _ (fun t => (ordered a x).count_eq t)

end Ternary.Sandwing
