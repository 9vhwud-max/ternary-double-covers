import Ternary.WaxwingFrame

/-! Two- and three-occurrence savings in the parity price. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

/-- Units recovered by charging only the low bit of the mark count. -/
def rebate (P : List (Box d)) :=
  census 1 1 (fun w => Active.count P w-Active.count P w%2)

theorem nonzero (x : Nat) : x%2=0 ∨ x%2=1 := by omega

theorem rebate_two (a b : Box d) : rebate [a,b]=2*link a b := by
  unfold rebate link
  rw [←census_mul]
  apply congrArg (census 1 1)
  funext w
  change mark w a+(mark w b+0)-(mark w a+(mark w b+0))%2=2*(mark w a*mark w b)
  rcases nonzero (vol w a) with r|r <;>
    rcases nonzero (vol w b) with s|s <;> simp [mark,r,s]

theorem rebate_three (h : Panel (a::b::c::A)) (p : Twice (a::b::c::A)) :
    rebate [a,b,c]=2*(link a b+link a c+link b c) := by
  unfold rebate link
  rw [←census_add,←census_add,←census_mul]
  apply congrArg (census 1 1)
  funext w
  have u := marks h p w
  simp only [total_cons] at u
  change total [a,b,c] (mark w)-total [a,b,c] (mark w)%2=_
  have z : total ([a,b,c] : List (Box d)) (mark w) =
      mark w a+mark w b+mark w c := by simp [total,Nat.add_assoc]
  rw [z]
  unfold mark at u ⊢
  rcases nonzero (vol w a) with r|r <;> rcases nonzero (vol w b) with s|s <;>
    rcases nonzero (vol w c) with t|t <;> simp [r,s,t] at u ⊢ <;> omega

theorem two (h : Panel (P++B)) (p : Twice (P++B)) (v : P.length=2) :
    2*2^d≤2^B.length*rebate P := by
  cases P with
  | nil => contradiction
  | cons a P =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show P.length=1 by simpa using v)
    have e := (entry (x:=a) (y:=b) (V:=B) (frame h p) rfl).1
    rw [rebate_two,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ e

theorem three (h : Panel (P++B)) (p : Twice (P++B)) (v : P.length=3)
    (s : 3≤B.length) : 5*2^d≤2^B.length*rebate P := by
  cases P with
  | nil => contradiction
  | cons a P =>
    cases P with
    | nil => simp at v
    | cons b P =>
      obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show P.length=1 by simpa using v)
      have f : Frame (2^d) link (a::b::c::B) := frame h p
      have t := triple f rfl (by omega)
      rw [Nat.pow_succ,Nat.mul_assoc] at t
      rw [rebate_three (A:=B) h p];exact t

end Ternary.Waxwing
