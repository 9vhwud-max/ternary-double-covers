import Ternary.WoodcockFraction

/-! Arithmetic of integer-scaled reciprocal powers of two. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

variable {α : Type} {T u : Nat} {R : List α} {g : α → Nat}

def Dyadic (T u : Nat) : Prop := ∃ k : Nat, 2^k*u=T

theorem positive (t : 0<T) (a : Dyadic T u) : 0<u := by
  obtain ⟨k,h⟩ := a
  by_cases b : u=0
  · rw [b,Nat.mul_zero] at h;omega
  omega

theorem multiple {k : Nat} (a : Dyadic T u) (b : T<2^(k+1)*u) :
    T ∣ 2^k*u := by
  obtain ⟨j,h⟩ := a
  have l : j≤k := by
    apply Nat.le_of_not_gt;intro e
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j from e))
    omega
  obtain ⟨r,w⟩ := Nat.exists_eq_add_of_le l
  rw [w,Nat.pow_add,Nat.mul_right_comm,h]
  exact Nat.dvd_mul_right _ _

theorem sum_multiple {k : Nat} (a : ∀ x∈R, Dyadic T (g x))
    (b : ∀ x∈R, T<2^(k+1)*g x) :
    T ∣ 2^k*total R g := by
  induction R with
  | nil => simp [total]
  | cons x R ih =>
    rw [total_cons,Nat.mul_add]
    exact Nat.dvd_add (multiple (a x List.mem_cons_self) (b x List.mem_cons_self))
      (ih (fun y m => a y (List.mem_cons_of_mem _ m)) (fun y m => b y (List.mem_cons_of_mem _ m)))

theorem gap {k : Nat} (t : 0<T) (a : Dyadic T u)
    (l : T<2^k*u) : 2*T≤2^k*u := by
  cases k with
  | zero =>
    obtain ⟨j,w⟩ := a
    have := Nat.mul_le_mul_right u (Nat.two_pow_pos j)
    rw [Nat.pow_zero,Nat.one_mul] at l;rw [Nat.one_mul] at this
    omega
  | succ k =>
    have h := multiple a l
    rw [Nat.pow_succ,Nat.mul_right_comm] at l ⊢
    have := Nat.le_of_dvd (by omega : 0<2^k*u) h
    omega

end Ternary.Waxwing
