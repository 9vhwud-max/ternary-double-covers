import Ternary.IbisCount

/-! Equality in the rank-two price is a finite alphabet of three rank profiles. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

open Hazel

variable {n : Nat} {A : List (Box (n+1))}

def pairBill (L : List (Box d)) :=
  3*d*C L 0 + (2*d+4)*C L 1 + 6*C L 2

def Alphabet (d a b c : Nat) :=
  (a=0 ∧ b=3 ∧ c=2*(d-1)) ∨ (a=2 ∧ b=0 ∧ c=2*d) ∨ (a=6 ∧ b=0 ∧ c=0)

theorem exact_pair (hd : 5 ≤ d) (h : Double L) (e : pairBill L = 18*d) :
    Alphabet d (C L 0) (C L 1) (C L 2) := by
  have t (a b c : Nat) :
      3*d*a + (2*d+4)*b + 6*c = (3*a+2*b)*d + 4*b + 6*c := by grind
  rw [pairBill,t] at e
  unfold Alphabet
  rcases bands h with ⟨a,b⟩|⟨a,b⟩|q
  · rw [a,b] at e; omega
  · rw [a,b] at e; omega
  rcases q with r|⟨r,p,q⟩|⟨r,p,q⟩|⟨r,p,q⟩
  · have u := Nat.mul_le_mul_right d r
    have z : 3*C L 0 + 2*C L 1 ≤ 18 := by
      by_cases m : 19 ≤ 3*C L 0 + 2*C L 1
      · have := Nat.mul_le_mul_right d m; omega
      omega
    omega
  all_goals rw [r] at e; omega

def Each (A : List (Box (n+1))) (p : List (Box n) → Prop) :=
  ∀ i v, p (restrictList A i v)

theorem compare {F G : List (Box n) → Nat}
    (h : Each A (fun B => F B ≤ G B)) : sumCuts F A ≤ sumCuts G A := by
  apply sumI_mono; intro i
  have := h i 0; have := h i 1; have := h i 2
  simp only [sum3]; omega

theorem all_tight {F G : List (Box n) → Nat}
    (h : Each A (fun B => F B ≤ G B)) (e : sumCuts F A = sumCuts G A) :
    Each A (fun B => F B = G B) := by
  let z (B) := G B - F B
  have p : sumCuts (fun B => z B + F B) A = sumCuts G A := by
    unfold sumCuts; apply congrArg sumI; funext i; apply congrArg sum3; funext v
    exact Nat.sub_add_cancel (h i v)
  rw [cut_add,e] at p
  intro i v
  have t : z (restrictList A i v) ≤ sumCuts z A :=
    Nat.le_trans (sum3ge (fun v => z (restrictList A i v)) v)
      (sumI_ge (fun i => sum3 fun v => z (restrictList A i v)) i)
  have u := h i v
  change G (restrictList A i v) - F (restrictList A i v) ≤ sumCuts z A at t
  omega

theorem const_sum (A : List (Box (n+1))) (p : Nat) :
    sumCuts (fun _ => p) A = 3*(n+1)*p := by
  have t := sumI_mul (3*p) (fun _ : Fin (n+1) => 1)
  rw [sumOne,Nat.mul_right_comm 3 p (n+1)] at t
  apply Eq.trans _ t
  unfold sumCuts; apply congrArg sumI; funext i
  simp only [sum3]; omega

theorem pair_total (A : List (Box (n+1))) :
    sumCuts pairBill A = 3*n*((n+1)*C A 0 + 2*C A 1) +
      (2*n+4)*(n*C A 1 + 4*C A 2) + 6*((n-1)*C A 2 + 6*C A 3) := by
  unfold pairBill
  rw [cut_add,cut_add,cut_mul,cut_mul,cut_mul]
  unfold sumCuts; rw [all_axes,all_axes,all_axes]; rfl

end Ternary.Ibis
