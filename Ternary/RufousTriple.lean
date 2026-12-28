import Ternary.RufousBoard

/-! A zero face with two forbidden singleton pairs determines every emitting axis. -/
namespace Ternary.Rufous
open Lower Chart
set_option maxHeartbeats 2760000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat}

theorem depth (h : Board B p) (a : Valid X) (t : X≠[]) (w : p X=0) :
    Spark B X := by
  apply Classical.byContradiction;intro n
  have := h.supply a t n
  omega

theorem edge_price (h : Ledger B p) (a : Valid X) (b : Free X i) (u : Cut) :
    p ((i,u)::X) ≤ 2*p X := by
  have := h.split a b
  simp only [Greylag.four] at this
  rcases choices u with rfl|rfl|rfl|rfl <;> omega

theorem down_zero (h : Ledger B p) (a : Valid X) (b : Free X i) (z : p X=0) (u : Cut) :
    p ((i,u)::X)=0 := by
  have := edge_price h a b u;omega

theorem twice (h : Board B p) (r : Arrow B j i) (s : Arrow B k i) (t : Arrow B l i)
    (a : j≠k) (b : j≠l) (c : k≠l) :
    ¬Pin (Stars B i) j ∧ p [(j,none),(i,none)]=0 :=
  saturated h.toLedger (valid_one i none) (free_one (arrow_ne r) none)
    (free_one (arrow_ne s) none) (free_one (arrow_ne t) none) a b c r s (tri_var t) (h.cap i)

theorem only_first (h : Spark B X) (a : (i,none)∈X) (b : (j,none)∈X) (c : (k,none)∈X)
    (r : ¬Pin (Stars B i) j) (s : ¬Pin (Stars B i) k) (e : j≠k) : Emits B X i := by
  obtain ⟨l,_,t⟩ := h
  by_cases f : l=i
  · exact f ▸ t
  by_cases g : l=j
  · subst l;exact (excludes s a c t f e).elim
  exact (excludes r a b t f g).elim

theorem triple (h : Board B p) (r : Arrow B j i) (s : Arrow B k i) (t : Arrow B l i)
    (a : j≠k) (b : j≠l) (c : k≠l) (u : Cut) :
    Three (At B [(l,u),(k,none),(j,none)]) i := by
  obtain ⟨f,z⟩ := twice h r s t a b c
  have g := (twice h s r t a.symm c b).1
  have m := arrow_ne r
  have n := arrow_ne s
  have o := arrow_ne t
  have v := valid_more (valid_one i none) (free_one m none) none
  have w := free_more (free_one n none) a.symm none
  have q := free_more (free_more (free_one o none) b.symm none) c.symm none
  have x := down_zero h.toLedger v w z none
  have y := down_zero h.toLedger (valid_more v w none) q x u
  have spark := depth h (valid_more (valid_more v w none) q u) (by simp) y
  have emit := only_first spark (by simp) (by simp) (by simp) f g a
  exact emits_three emit (by simp [Free,m.symm,n.symm,o.symm]) (by simp)

end Ternary.Rufous
