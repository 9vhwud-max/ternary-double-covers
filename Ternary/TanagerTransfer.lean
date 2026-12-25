import Ternary.TanagerRow

/-! A transfer rule for two conditional prices in every dimension. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Petrel
open Hazel (shout shout_cost shout_both sumCuts)
variable {d : Nat} {B : List (Box (d+1))} {s i j : Fin (d+1)}

/-- Transfer a pair of conditional prices to every cover with three
    parallel lines. No independence among sections is assumed. -/
theorem transfer {P : List (Box d) → Nat} {b k : Nat}
    (lo : ∀ A, Double A → C A 0=0 → b≤P A+k*(C A 1-5))
    (hi : ∀ A, Double A → C A 0=2 → b+2*k≤P A+k*C A 1)
    (h : Double B) (a : C B 0=0) (l : C B 1=3) :
    3*b*(d+1)+6*k+2*k*(6*d)≤sumCuts P B+2*k*(3*C B 2) := by
  obtain ⟨s,y,z⟩ := star h a l
  have q : Hub B s := ⟨h,a,l,y,z⟩
  have u (i) : 3*b+6*k*(if i=s then 1 else 0)≤cost P B i+2*k*over B s i := by
    by_cases t : i=s
    · subst i; simpa only [ite_true,Nat.mul_one] using q.centre hi
    rw [ite_eq_right t,Nat.mul_zero,Nat.add_zero]
    exact q.blank t lo
  have v := sumI_mono u
  have e : sumI (cost P B)=sumCuts P B := rfl
  rw [sumI_add,Wagtail.p_one,sumI_mul,sumI_delta,sumI_add,e,sumI_mul] at v
  have m := Nat.mul_le_mul_left (2*k) q.total
  rw [Nat.mul_add] at m
  omega

end Ternary.Tanager
