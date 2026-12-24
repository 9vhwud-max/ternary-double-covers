import Ternary.PetrelBid

/-! At most three of the five two-point children can be weak. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem line_total (A : List (Box 6)) (i : Fin 6) :
    lineSum A (fun B => C B 1) i+Xi A i=C A 1+2*spoke A i := by
  have e (j : Fin 6) :
      sum3 (Y A i j)+(if j=i then Xi A i else 0)=Xi A j+2*Xij A i j := by
    by_cases ij : i=j
    · subst j; simp [sum3,y_self,Xij]
    rw [ite_eq_right (Ne.symm ij),Nat.add_zero,Y_sum _ _ _ ij]
  have g := congrArg sumI (funext e)
  have p : sumI (fun j => if j=i then Xi A i else 0)=Xi A i := by
    have z := sumI_mul (Xi A i) (fun j => if j=i then 1 else 0)
    rw [sumI_delta,Nat.mul_one] at z
    apply Eq.trans _ z
    apply congrArg sumI; funext j; split <;> simp
  rw [sumI_add,p,sumI_add,sum_Xi,sumI_mul] at g
  simp only [sum3,sumI_add,sumY] at g
  exact g

theorem bid_required (b : C A 1=5) (u : 2≤Xi A u₀) :
    lineSum A weak u₀≤1 ∨
    6*lineSum A weak u₀≤3+2*sumI (bid A u₀) := by
  by_cases p : lineSum A weak u₀≤1
  · exact .inl p
  right
  have e : bid A u₀=Xij A u₀ := by
    funext j; rw [bid,ite_eq_left (show 2≤lineSum A weak u₀ by omega)]
  rw [e]
  have z := line_total A u₀
  unfold spoke at z
  have t (B : List (Box 5)) : 6*weak B≤C B 1 := by unfold weak; split <;> omega
  have q : 6*lineSum A weak u₀≤lineSum A (fun B => C B 1) u₀ := by
    have := t (restrictList A u₀ 0); have := t (restrictList A u₀ 1)
    have := t (restrictList A u₀ 2)
    simp only [lineSum,sum3]; omega
  omega

theorem Twin.budget (F : Twin A r₀ s₀) :
    lineSum A weak r₀ + lineSum A weak s₀≤3 := by
  have := bid_required F.b (u₀:=r₀) (by rw [F.two]; decide)
  have := bid_required F.b (u₀:=s₀) (by rw [F.three]; decide)
  have := F.bound; omega

end Ternary.Petrel
