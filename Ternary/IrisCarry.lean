import Ternary.IrisParity

/-! Transport of the second bit. A missing child is paid for by a low bit
on the projection, not by a count of arbitrary projected edges. -/
namespace Ternary.IrisDigits
open Lower Chart SupportCode DawnMix Active IrisGap
set_option maxHeartbeats 3200000
variable {d : Nat}

def send (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if axis x i = none then G d (stars x)*digit (count L x) else 0

def receive (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if axis x i = none then 0 else G d (stars x+1)*(digit (count L x)+count L x%2)

private theorem bits (a b c e p : Nat) (h : a+(b+c+e)=2*p) :
    digit a ≤ (digit b+b%2)+(digit c+c%2)+(digit e+e%2)+p%2 := by
  unfold digit;omega

theorem lineTransfer (L : List (Box (d+1))) (i : Fin (d+1)) :
    census 1 1 (send L i) ≤ census 1 1 (receive L i)+6*pay L := by
  have a := Nat.le_trans (lowClip (Iris.erase L i)) (Nat.mul_le_mul_left 6 (dropLow L i))
  apply Nat.le_trans _ (Nat.add_le_add_left a _)
  rw [Iris.lineCensus i,Iris.lineCensus i (receive L i),←census_add]
  apply census_mono; intro x
  simp only [send,receive,extendAxis,extendStars,ite_true,reduceCtorEq,ite_false,
    Nat.zero_add,Nat.add_zero]
  have z := bits _ _ _ _ _ (Iris.lineCounts L i x).2
  have t := Nat.mul_le_mul_left (G (d+1) (stars x+1)) z
  have v := Nat.mul_le_mul_right (count (Iris.erase L i) x%2)
    (show G (d+1) (stars x+1) ≤ G d (stars x+1) by unfold G;omega)
  simp only [Nat.mul_add] at t ⊢
  omega

private theorem countFree (x : Window d) (a : Nat) :
    sumI (fun i => if axis x i = none then a else 0) = stars x*a ∧
    sumI (fun i => if axis x i = none then 0 else a) = (d-stars x)*a := by
  induction d with
  | zero => simp [sumI,stars]
  | succ d ih =>
    have t := stars_le x.2
    rw [sumI,sumI,stars]
    change (if x.1 = none then a else 0) +
      sumI (fun i => if axis x.2 i = none then a else 0) = _ ∧
      (if x.1 = none then 0 else a) +
      sumI (fun i => if axis x.2 i = none then 0 else a) = _
    rw [(ih x.2).1,(ih x.2).2]
    by_cases e : x.1 = none
    · simp only [e,ite_true,Nat.succ_sub_succ,Nat.succ_mul];omega
    · simp only [e,ite_false,Nat.succ_sub t,Nat.succ_mul];omega


theorem highFlow (L : List (Box d)) :
    census 1 1 (fun x => stars x*(G d (stars x)*digit (count L x))) ≤
      census 1 1 (fun x => (d-stars x)*(G d (stars x+1)*digit (count L x))) + 12*d*pay L := by
  have line (i : Fin d) : census 1 1 (send L i) ≤ census 1 1 (receive L i)+6*pay L := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ => exact lineTransfer L i
  have t := sumI_mono line
  have c (n k : Nat) : sumI (fun _ : Fin n => k) = n*k := by
    induction n with
    | zero => simp [sumI]
    | succ n ih => simp only [sumI,ih,Nat.succ_mul];omega
  rw [sumI_add,c,←census_sumI,←census_sumI] at t
  unfold send receive at t
  simp only [(countFree _ _).1,(countFree _ _).2] at t
  have b := census_mono 1 1 (fun x => Nat.mul_le_mul_right (G d (stars x+1)*(count L x%2))
    (Nat.sub_le d (stars x)))
  rw [census_mul 1 1 d] at b
  have m := Nat.le_trans b (Nat.mul_le_mul_left d (Nat.le_trans (lowClip L) (Nat.mul_le_mul_left _ (lowCost L))))
  simp only [Nat.mul_add,census_add] at t
  rw [←Nat.mul_assoc d 6,Nat.mul_comm d] at m t
  simp only [Nat.mul_assoc] at m t ⊢
  omega

private theorem factor (d s : Nat) (le : s ≤ d) :
    d*G d s + 2*((d-s)*G d (s+1)) ≤ 2*(s*G d s)+8*d := by
  have := Nat.mul_le_mul_left (d-s) (show G d (s+1) ≤ G d s+4 by unfold G;omega)
  have := congrArg (fun v => v*G d s) (Nat.sub_add_cancel le)
  by_cases u : 3*d ≤ 4*s
  · have := Nat.mul_le_mul_right (G d s) u;grind
  rw [show G d s=0 by unfold G;omega] at *
  grind

private theorem small (q : Nat) : digit q ≤ err q := by
  by_cases e : q=8
  · subst q;decide
  have h := (elementary q).1
  have : 0 < err q := by
    rcases Nat.lt_or_gt_of_ne e with v|v
    · have := (elementary q).2.2;omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ q by omega)
    simp only [err,Nat.mul_add,Nat.add_mul];omega
  unfold digit;omega

theorem highTail (L : List (Box d)) (p : 0 < d) :
    census 1 1 (fun x => G d (stars x)*digit (count L x)) ≤ 32*pay L := by
  have f (s q : Nat) (l : s ≤ d) :
      d*(G d s*digit q) + 2*((d-s)*(G d (s+1)*digit q)) ≤
      2*(s*(G d s*digit q)) + 8*d*err q := by
    have := Nat.mul_le_mul_right (digit q) (factor d s l)
    have := Nat.mul_le_mul_left d (small q)
    grind
  have a := census_mono 1 1 (fun x => f (stars x) (count L x) (stars_le x))
  rw [census_add,census_add,census_mul,census_mul 1 1 2,census_mul 1 1 2,census_mul 1 1 (8*d)] at a
  have := highFlow L
  apply Nat.le_of_mul_le_mul_left _ p
  unfold pay at *
  rw [Nat.mul_left_comm d 32]
  simp only [Nat.mul_assoc] at *
  omega

end Ternary.IrisDigits
