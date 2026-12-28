import Ternary.WaxwingUnit

/-! The least positive slack in a dyadic partial sum, with its first rigidity test. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

variable {α : Type} {T u : Nat} {R : List α} {g : α → Nat}

theorem reordered {S : List α} (e : R.Perm S) (g : α → Nat) :
    total R g=total S g := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ ih ig => exact ih.trans ig

theorem big_slack {n : Nat} (_t : 0<T)
    (a : ∀ x∈R, Dyadic T (g x)) (h : total R g<T)
    (w : ¬∃ x∈R, 2^(n+1)*g x≤T) :
    2^(n+1)*total R g+T<2^(n+1)*T := by
  have q := sum_multiple (k:=n) a (fun x m => Nat.lt_of_not_ge (fun b => w ⟨x,m,b⟩))
  have u := Nat.dvd_sub (Nat.dvd_mul_left T (2^n)) q
  have r := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos n)
  have := Nat.le_of_dvd (by omega : 0<2^n*T-2^n*total R g) u
  rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_right_comm (2^n) 2 T]
  omega

/-- A strict partial sum of k inverse powers of two misses at least
one part in 2^k. Equality at nonzero length uses a half. -/
theorem slack {k : Nat} (l : R.length=k) (t : 0<T)
    (a : ∀ x∈R, Dyadic T (g x)) (h : total R g<T) :
    2^k*total R g+T≤2^k*T ∧
    (2^k*total R g+T=2^k*T → 0<k → ∃ x∈R, T≤2*g x) := by
  induction k generalizing R with
  | zero =>
    have b := List.length_eq_zero_iff.mp l
    subst R
    simp [total]
  | succ n ih =>
    by_cases w : ∃ x∈R, 2^(n+1)*g x≤T
    · obtain ⟨x,m,b⟩ := w
      have p := List.perm_cons_erase m
      have u := reordered p g
      rw [total_cons] at u
      have r : (R.erase x).length=n := by
        have v := p.length_eq;rw [List.length_cons] at v;omega
      obtain ⟨v,y⟩ := ih r (fun z k => a z (List.mem_of_mem_erase k)) (by omega)
      rw [u,Nat.mul_add]
      simp only [Nat.pow_succ,Nat.mul_right_comm (2^n) 2] at b ⊢
      refine ⟨by omega,fun e _ => ?_⟩
      by_cases c : n=0
      · rw [c] at r e
        rw [List.length_eq_zero_iff.mp r] at e
        simp [total] at e
        exact ⟨x,m,by omega⟩
      obtain ⟨z,k,f⟩ := y (by omega) (by omega)
      exact ⟨z,List.mem_of_mem_erase k,f⟩
    have := big_slack t a h w
    exact ⟨by omega,fun _ _ => False.elim (by omega)⟩

end Ternary.Waxwing
