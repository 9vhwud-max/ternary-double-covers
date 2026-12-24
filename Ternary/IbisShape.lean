import Ternary.IbisExact

/-! Which profiles occur simultaneously at the cubic thresholds? -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

open Hazel

variable {n : Nat} {A : List (Box (n+1))}

theorem all_letters (hd : 5 ≤ n) (h : Double A)
    (e : sumCuts pairBill A = 3*(n+1)*(18*n)) :
    Each A (fun B => Alphabet n (C B 0) (C B 1) (C B 2)) := by
  have p : Each A (fun B => 18*n ≤ pairBill B) := by
    intro i v
    exact pair_price (by omega) (restrict_double h i v)
  have t := all_tight (F:=fun _ => 18*n) (G:=pairBill) p ((const_sum A (18*n)).trans e.symm)
  intro i v
  exact exact_pair hd (restrict_double h i v) (t i v).symm

theorem nine_shape (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 0) (b : C A 1 = 9) (c : C A 2 = 0) (t : C A 3 = n*(n-1)) :
    Each A (fun B => (C B 0=0 ∧ C B 1=3 ∧ C B 2=2*(n-1)) ∨
                       (C B 0=6 ∧ C B 1=0 ∧ C B 2=0)) := by
  have r := all_letters hd h (by
    rw [pair_total,a,b,c,t]
    have q : n = n-1+1 := by omega
    have u (m : Nat) :
        3*(m+1)*((m+1+1)*0+2*9) + (2*(m+1)+4)*((m+1)*9+4*0) +
        6*(m*0+6*((m+1)*m)) = 3*(m+1+1)*(18*(m+1)) := by grind
    simpa only [← q] using u (n-1))
  have e : Each A (fun B => C B 0 + 2*C B 1 ≤ 6) := by
    intro i v; have u := r i v; unfold Alphabet at u; omega
  have u := all_tight (F:=fun B => C B 0 + 2*C B 1) (G:=fun _ => 6) e (by
    rw [cut_add,cut_mul,const_sum]
    unfold sumCuts; rw [all_axes,all_axes,a,b,c]; grind)
  intro i v
  have := u i v
  rcases r i v with y|y|y
  · exact .inl y
  · omega
  · exact .inr y

theorem six_shape (hd : 5 ≤ n) (h : Double A)
    (a : C A 0 = 6) (b : C A 1 = 0) (c : C A 2 = 0) (t : C A 3 = (n+1)*n) :
    Each A (fun B => C B 0=2 ∧ C B 1=0 ∧ C B 2=2*n) := by
  have r := all_letters hd h (by rw [pair_total,a,b,c,t]; grind)
  have z := all_tight (A:=A) (F:=fun _ => 0) (G:=fun B => C B 1) (fun _ _ => Nat.zero_le _) (by
    rw [const_sum]; unfold sumCuts; rw [all_axes,b,c]; simp)
  have e : Each A (fun B => 2 ≤ C B 0) := by
    intro i v; have u := r i v; have := z i v
    unfold Alphabet at u; omega
  have u := all_tight (F:=fun _ => 2) (G:=fun B => C B 0) e (by
    rw [const_sum]; unfold sumCuts; rw [all_axes,a,b]; omega)
  intro i v
  have q := r i v; have := u i v
  unfold Alphabet at q; omega

end Ternary.Ibis
