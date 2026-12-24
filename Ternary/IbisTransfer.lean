import Ternary.IbisShape

/-! Universal transfer of any new star, six-point or twin floor; no rate parameter. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

open Hazel

variable {n : Nat} {A : List (Box (n+1))}

def Floor (n a b c w : Nat) : Prop :=
  ∀ B : List (Box n), Double B → C B 0=a → C B 1=b → C B 2=c → w ≤ 6*C B 3

theorem star_count (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 0) (b : C A 1 = 9) (c : C A 2 = 0) (t : C A 3 = n*(n-1)) :
    sumCuts (fun B => if C B 1 = 3 then 1 else 0) A = 3*n := by
  let F := fun B : List (Box n) => if C B 1 = 3 then 1 else 0
  have u : sumCuts (fun B => 3*F B) A = sumCuts (fun B => C B 1) A := by
    unfold sumCuts; apply congrArg sumI; funext i; apply congrArg sum3; funext v
    have q := nine_shape hd h a b c t i v
    simp only [F] at q ⊢; split <;> omega
  rw [cut_mul,show sumCuts (fun B => C B 1) A = n*9 by
    unfold sumCuts; rw [all_axes,b,c]; simp] at u
  change sumCuts F A = 3*n; omega

theorem nine_transfer (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 0) (b : C A 1 = 9) (c : C A 2 = 0) (t : C A 3 = n*(n-1))
    {S B : Nat} (p : Floor n 0 3 (2*(n-1)) S) (q : Floor n 6 0 0 B) :
    n*S + B ≤ 2*((n-2)*(n*(n-1)) + 8*C A 4) := by
  have z : Each A (fun R => B*C R 0 + (2*S)*C R 1 ≤ 36*C R 3) := by
    intro i v
    have e := restrict_double h i v
    rcases nine_shape hd h a b c t i v with ⟨u,r,w⟩|⟨u,r,w⟩
    · have := p _ e u r w
      rw [u,r]; omega
    · have := q _ e u r w
      rw [u,r]; omega
  have g := compare (F:=fun R => B*C R 0 + (2*S)*C R 1) (G:=fun R => 36*C R 3) z
  rw [cut_add,cut_mul,cut_mul,cut_mul] at g
  unfold sumCuts at g
  rw [all_axes,all_axes,all_axes,a,b,c,t] at g
  rw [show B*((n+1-0)*0+2*(0+1)*9)+2*S*((n+1-1)*9+2*(1+1)*0)=18*(n*S+B) by
    rw [Nat.add_sub_cancel]; grind] at g
  change 18*(n*S+B) ≤ 36*((n-2)*(n*(n-1)) + 8*C A 4) at g
  omega

theorem six_transfer (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 6) (b : C A 1 = 0) (c : C A 2 = 0) (t : C A 3 = (n+1)*n)
    {D : Nat} (p : Floor n 2 0 (2*n) D) :
    (n+1)*D ≤ 2*((n-2)*((n+1)*n) + 8*C A 4) := by
  have z : Each A (fun R => D ≤ 6*C R 3) := by
    intro i v
    obtain ⟨u,r,w⟩ := six_shape hd h a b c t i v
    exact p _ (restrict_double h i v) u r w
  have g := compare (F:=fun _ => D) (G:=fun R => 6*C R 3) z
  rw [const_sum,cut_mul,Nat.mul_assoc] at g
  unfold sumCuts at g
  rw [all_axes,t] at g
  change 3*((n+1)*D) ≤ 6*((n-2)*((n+1)*n) + 8*C A 4) at g
  omega

end Ternary.Ibis
