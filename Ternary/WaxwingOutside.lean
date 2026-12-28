import Ternary.WaxwingCross

/-! A uniform compression bound for every selected subfamily. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

theorem short (p : Frame (2^d) link (P++B)) (v : 2≤P.length)
    (a : Box d) (x : a∈P) : total B (link a)<2^d := by
  have q := (List.perm_cons_erase x).append (List.Perm.refl B)
  rw [List.cons_append] at q
  have e := p.row _ _ q
  rw [total_cat] at e
  have b := q.length_eq
  rw [List.length_append,List.length_cons,List.length_append] at b
  obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (by omega : 0<(P.erase a).length))
  have g := positive p.size (p.unit _ (List.mem_append_left _ x) _
    (List.mem_append_left _ (List.mem_of_mem_erase m)))
  have := Rosefinch.top (link a) m;omega

theorem outside (p : Frame (2^d) link (P++B)) (v : 2≤P.length)
    (a : Box d) (x : a∈P) :
    2^B.length*total B (link a)+2^d≤2^B.length*2^d := by
  exact (slack rfl p.size
    (fun b m => p.unit _ (List.mem_append_left _ x) _ (List.mem_append_right _ m))
    (short p v a x)).1

theorem add_up {U : List (Box d)} {n t : Nat} {f : Box d → Nat}
    (p : ∀ a∈U, n*f a+t≤n*t) :
    n*total U f+t*U.length≤n*(t*U.length) := by
  induction U with
  | nil => simp [total]
  | cons a U ih =>
    have q := p a List.mem_cons_self
    have := ih (fun b m => p b (List.mem_cons_of_mem _ m))
    rw [total_cons,List.length_cons,Nat.mul_add,Nat.mul_succ,Nat.mul_add];omega

theorem compression (h : Panel (P++B)) (p : Twice (P++B)) (v : 2≤P.length) :
    2^d*P.length≤2^B.length*rebate P := by
  have q := add_up (outside (frame h p) v)
  have e := congrArg (fun u => 2^B.length*u) (rebate_cross h p)
  rw [Nat.mul_add] at e;omega

end Ternary.Waxwing
