import Ternary.ReuseFanJoint

/-! The plane count does not have to be summed across components, even
when a single completing identity is used in different islands. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier.FF
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

variable {b : Box d} {B : List (Box d)}
variable {A : Box d → Fin d → Window d → Nat}

noncomputable def assigned (L : List (Box d)) (A : Box d → Fin d → Window d → Nat)
    (b : Box d) (i j : Fin d) :=
  if ∃ x, A b j x ≠ 0 then component L i j else 0

private theorem stream (r : Routing L B A) (n : allAt i (A b i) x ≠ 0) :
    serves L i x ∧ ∃ y, A b i y ≠ 0 := by
  have t : ∃ v, A b i (put x i v) ≠ 0 := by
    apply Classical.byContradiction; intro neg
    have z (v) : A b i (put x i v) = 0 := Classical.byContradiction fun u => neg ⟨v,u⟩
    apply n; simp [allAt,sum4,sum3,z]
  obtain ⟨v,e⟩ := t
  have y := keep (site (line_hit r e).1).1 (axis x i)
  simp only [put_twice,put_back] at y
  exact ⟨y,_,e⟩

theorem width (w : Five L) (r : Routing L B A) {q : Nat}
    (h : ∀ i, sumI (assigned L A b i) ≤ q) (x : Window d) : streams A b x ≤ q := by
  by_cases u : ∃ i, allAt i (A b i) x ≠ 0
  case neg =>
    have z (i) : allAt i (A b i) x = 0 := Classical.byContradiction fun p => u ⟨i,p⟩
    simp only [streams,z,sumI_zero,Nat.zero_le]
  obtain ⟨i,p⟩ := u
  apply Nat.le_trans _ (h i)
  apply sumI_mono; intro j
  by_cases e : allAt j (A b j) x = 0
  · rw [e]; exact Nat.zero_le _
  obtain ⟨s,v⟩ := stream r e
  have t := linked (stream r p).1 s
  have a : assigned L A b i j = 1 := by simp [assigned,v,component,t]
  rw [a]
  apply Nat.le_trans _ (once w j b x)
  have h (v) := r.valid b j (put x j v)
  have a := h none; have e := h (some 0); have k := h (some 1); have u := h (some 2)
  simp only [allAt,sum4,sum3]; omega

theorem mean (w : Five L) (r : Routing L B A) {q : Nat}
    (h : ∀ i, sumI (assigned L A b i) ≤ q) :
    quota A b ≤ 2^d * min 3 q := by
  have e (x) := Nat.mul_le_mul_right (oddHit x b) (width w r h x)
  have a := census_mono 1 1 e
  simp only [Nat.mul_comm (streams _ _ _) (oddHit _ _),census_mul,odd_count] at a
  change touched A b ≤ q * 2^d at a
  rw [Nat.mul_comm (2^d)]
  by_cases u : q ≤ 3
  · rw [Nat.min_eq_right u]; exact Nat.le_trans (Nat.min_le_right _ _) a
  rw [Nat.min_eq_left (show 3 ≤ q by omega)]
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))

theorem spread (cov : Double L) (w : Five L) (r : Routing L B A)
    (q : Box d → Nat) (h : ∀ b ∈ B, ∀ i, sumI (assigned L A b i) ≤ q b) :
    15*2^d < total B (fun b => min 3 (q b)) + 15*L.length := by
  have a := total_le B (quota A) (fun b => 2^d * min 3 (q b))
    (fun b m => mean w r (h b m))
  rw [total_scale B (fun b => min 3 (q b))] at a
  have u := strict_routed cov w r
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 15,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_add,Nat.mul_left_comm _ 15]
  omega

end Ternary.Active.Refine.Foot.Offset.Carrier.FF
