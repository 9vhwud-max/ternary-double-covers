import Ternary.WaxwingMarks

/-! Common marks implement the scaled symmetric matrix for actual partial doubles. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

theorem sum_link (x : Box d) (V : List (Box d)) :
    total V (link x)=census 1 1 (fun w => mark w x * total V (mark w)) := by
  induction V with
  | nil =>
    change 0=census 1 1 (fun w => mark w x*0)
    simp only [Nat.mul_zero]
    rw [census_const,Nat.zero_mul]
  | cons b V ih =>
    simp only [total_cons,Nat.mul_add,census_add,ih]
    rfl

theorem matched (h : Panel (a::A)) (p : Twice (a::A)) : total A (link a)=2^d := by
  rw [sum_link]
  have e (w : Window d) : mark w a*total A (mark w)=mark w a := by
    rcases (show mark w a=0 ∨ mark w a=1 by unfold mark;omega) with z|z
    · rw [z,Nat.zero_mul]
    have x := count_eq h p List.mem_cons_self z
    rw [total_cons,z] at x
    rw [z,Nat.one_mul];omega
  simp only [e]
  exact unit_marks a

theorem frame (h : Panel A) (p : Twice A) : Frame (2^d) link A := by
  refine ⟨Nat.two_pow_pos d,flip,fun _ m _ n => unit (aligned h m n),
    fun _ m _ n _ q => near (aligned h m n) (aligned h m q),?_⟩
  intro x V e
  apply matched
  · intro i
    rcases h i with t|⟨v,t⟩
    · exact .inl (fun b m => t b (e.mem_iff.mpr m))
    exact .inr ⟨v,fun b m => t b (e.mem_iff.mpr m)⟩
  intro y;rw [←perm_hit e];exact p y

end Ternary.Waxwing
