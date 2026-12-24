import Ternary.HazelBands

/-! One operator transports any nonnegative four-term tariff through all axis sections. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def sumCuts (f : List (Box d) → Nat) (A : List (Box (d+1))) :=
  sumI fun i => sum3 fun v => f (restrictList A i v)

theorem cut_add (f g : List (Box d) → Nat) (A : List (Box (d+1))) :
    sumCuts (fun L => f L + g L) A = sumCuts f A + sumCuts g A := by
  unfold sumCuts
  rw [← sumI_add]; apply congrArg sumI; funext i; simp only [sum3]; omega

theorem cut_mul (a : Nat) (f : List (Box d) → Nat) (A : List (Box (d+1))) :
    sumCuts (fun L => a * f L) A = a * sumCuts f A := by
  unfold sumCuts
  rw [← sumI_mul]; apply congrArg sumI; funext i; simp only [sum3,Nat.mul_add]

theorem cut_ge {A : List (Box (d+1))} (h : Double A)
    {m : Nat} {f : List (Box d) → Nat} (p : ∀ B, Double B → m ≤ f B) :
    3*(d+1)*m ≤ sumCuts f A := by
  have e : 3*(d+1)*m = sumI (fun _ : Fin (d+1) => (3*m)*1) := by
    rw [sumI_mul,sumOne,Nat.mul_right_comm]
  rw [e]
  apply sumI_mono; intro i
  have := p _ (restrict_double h i 0)
  have := p _ (restrict_double h i 1)
  have := p _ (restrict_double h i 2)
  simp only [sum3]
  omega

theorem lift_four {a b c t m : Nat} {A : List (Box (d+1))} (h : Double A)
    (p : ∀ B : List (Box d), Double B → m ≤ a*C B 0 + b*C B 1 + c*C B 2 + t*C B 3) :
    3*(d+1)*m ≤
      a*((d+1)*C A 0 + 2*C A 1) +
      b*(d*C A 1 + 4*C A 2) +
      c*((d-1)*C A 2 + 6*C A 3) +
      t*((d-2)*C A 3 + 8*C A 4) := by
  have u := cut_ge (f:=fun B => a*C B 0 + b*C B 1 + c*C B 2 + t*C B 3) h p
  rw [cut_add,cut_add,cut_add,cut_mul,cut_mul,cut_mul,cut_mul] at u
  unfold sumCuts at u
  rw [all_axes,all_axes,all_axes,all_axes] at u
  exact u

end Ternary.Hazel
