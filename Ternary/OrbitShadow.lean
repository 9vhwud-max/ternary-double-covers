import Ternary.OrbitRouted

/-! A completion serving along many directions casts a large shadow
on its own marked cube, reducing the bill on the opposite letters. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b : Box d}
  {B : List (Box d)} {A : Box d → Fin d → Window d → Nat}

def shadow (A : Box d → Fin d → Window d → Nat) (b : Box d) (x : Window d) :=
  oddHit x b * paths A b x

private theorem diag (x : Window d) (i : Fin d) (a : Nat) :
    sum4 (fun v => if v = axis x i then a else 0) = a := by
  cases p : axis x i with
  | none => simp [sum4,sum3]
  | some k =>
    have f : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases f with rfl|rfl|rfl <;> simp [sum4,sum3]

private theorem row (cov : Double L) (r : Legal L B A) (e : A b i x ≠ 0) (j : Fin d) :
    bit L x j + allAt i (fun y => oddHit y b * allAt j (A b j) y) x ≤
      1 + active A b j + (if j=i then 1 else 0) := by
  by_cases h : active A b j = 0
  · have zero (y : Window d) : allAt j (A b j) y = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (masked r b y j) (Nat.le_of_eq h))
    simp only [zero,Nat.mul_zero]
    simp only [allAt,sum4,sum3]; unfold bit; split <;> omega
  have u := r.valid _ _ _ e
  have m := (List.mem_filter.mp u.2.1).1
  have f (v : Cut) : (if v = axis x i then bit L x j else 0) +
      oddHit (put x i v) b * allAt j (A b j) (put x i v) ≤ bit L (put x i v) j := by
    split
    · rename_i t
      rw [t,put_back,u.2.2,Nat.zero_mul,Nat.add_zero]
      exact Nat.le_refl _
    rw [Nat.zero_add]; exact streamed r m _ _
  have p := across cov (cert u.1.2).2.1 j
  have q := diag x i (bit L x j)
  have := f none; have := f (some 0); have := f (some 1); have := f (some 2)
  simp only [allAt,sum4,sum3] at p q
  rw [allAt,sum4,sum3]
  omega

theorem trade (cov : Double L) (r : Legal L B A) (e : A b i x ≠ 0) :
    deg L x + allAt i (shadow A b) x ≤ d + span A b + 1 := by
  have u := sumI_mono (row cov r e)
  simp only [sumI_add,sumI_delta,ones] at u
  rw [all_sum i (fun j y => oddHit y b * allAt j (A b j) y)] at u
  simp only [sumI_mul] at u
  exact u

def coeff (d H q : Nat) := H*H - 6*H + 3*(d+q+1)
noncomputable def price (L : List (Box d)) (H : Nat) (x : Window d) :=
  H*H - 6*H + 3*deg L x

noncomputable def ticket (L : List (Box d)) (A : Box d → Fin d → Window d → Nat)
    (H : Nat) (b : Box d) (i : Fin d) (x : Window d) := A b i x * price L H x

private theorem debit (cov : Double L) (r : Legal L B A) (b : Box d) (i : Fin d)
    (x : Window d) (H : Nat) :
    2*ticket L A H b i x + 6*(A b i x * allAt i (shadow A b) x) ≤
      coeff d H (span A b) * (A b i x * allAt i (fun y => oddHit y b) x) := by
  by_cases z : A b i x = 0
  · simp [ticket,z]
  have t := trade cov r z
  have a := two (r.valid _ _ _ z).2.1
  have k : A b i x = 1 := by have := r.unit b i x; omega
  simp only [ticket,a,price,coeff,k,Nat.one_mul]
  omega

theorem quadratic (cov : Double L) (r : Legal L B A) (b : Box d) (H : Nat) :
    2*census 1 1 (fun x => sumI (fun i => ticket L A H b i x)) +
      6*census 1 1 (fun y => shadow A b y * paths A b y) ≤
    coeff d H (span A b) * census 1 1 (shadow A b) := by
  have one (i : Fin d) := census_mono 1 1 (fun x => debit cov r b i x H)
  have ex (i : Fin d) : 2*census 1 1 (ticket L A H b i) +
      6*census 1 1 (fun y => shadow A b y * allAt i (A b i) y) ≤
      coeff d H (span A b) * census 1 1 (fun y => oddHit y b * allAt i (A b i) y) := by
    have u := one i
    rw [census_add,census_mul,census_mul,census_mul,line_swap i (A b i) (shadow A b),
      line_swap i (A b i) (fun y => oddHit y b)] at u
    exact u
  have u := sumI_mono ex
  rw [sumI_add,sumI_mul,sumI_mul,sumI_mul,←census_sumI 1 1 (ticket L A H b),
    ←census_sumI 1 1 (fun i y => shadow A b y * allAt i (A b i) y),
    ←census_sumI 1 1 (fun i y => oddHit y b * allAt i (A b i) y)] at u
  simp only [sumI_mul] at u
  exact u

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
