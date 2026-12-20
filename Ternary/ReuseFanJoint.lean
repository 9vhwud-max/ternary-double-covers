import Ternary.ReuseFanLedger

/-! Ticket routing: we can choose different completing boxes on different
lines. Reuse can then be bounded by marked companions or by component widths. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier.FF
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

variable {b : Box d} {B : List (Box d)}
variable {A : Box d → Fin d → Window d → Nat}

structure Routing (L B : List (Box d)) (A : Box d → Fin d → Window d → Nat) : Prop where
  valid : ∀ b i x, A b i x ≤ used L b i x
  full : ∀ i x, Issued L i x → ∃ b ∈ B, A b i x = 1

theorem natural (h : Covers L B) : Routing L B (used L) where
  valid _ _ _ := Nat.le_refl _
  full i x p := by
    obtain ⟨b,m,t⟩ := h i x p
    exact ⟨b,m,ite_eq_left t⟩

noncomputable def due (L : List (Box d)) (A : Box d → Fin d → Window d → Nat)
    (b : Box d) (i : Fin d) (x : Window d) := A b i x * (3 + crowd L x)

def streams (A : Box d → Fin d → Window d → Nat) (b : Box d) (x : Window d) :=
  sumI (fun i => allAt i (A b i) x)

def touched (A : Box d → Fin d → Window d → Nat) (b : Box d) :=
  census 1 1 (fun x => oddHit x b * streams A b x)

def quota (A : Box d → Fin d → Window d → Nat) (b : Box d) :=
  min (capacity b * 2^d) (touched A b)

theorem line_hit (r : Routing L B A) (n : A b i x ≠ 0) : Use L b i x := by
  have a := r.valid b i x
  unfold used at a
  split at a
  · assumption
  omega

private theorem companion (w : Five L) (r : Routing L B A) (b : Box d) (i : Fin d) :
    census 1 1 (due L A b i) ≤
      4*census 1 1 (fun y => oddHit y b * allAt i (A b i) y) := by
  have row (x) : due L A b i x ≤
      4*(A b i x * allAt i (fun y => oddHit y b) x) := by
    by_cases n : A b i x = 0
    · simp [due,n]
    have u := line_hit r n
    have p := u.2.1
    have t : allAt i (fun y => oddHit y b) x = 2 := by
      have s (a : Side) : sum4 (edge a) = 2 := by
        cases a <;> rename_i k <;> revert k <;> decide
      unfold allAt
      simp only [in_line (List.mem_filter.mp p).2]
      exact s _
    rw [t,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by have := cap w x; omega)
  have h := census_mono 1 1 row
  rw [census_mul,line_swap] at h
  exact h

theorem quota_bound (w : Five L) (r : Routing L B A) (b : Box d) :
    census 1 1 (fun x => sumI (fun i => due L A b i x)) ≤ 4*quota A b := by
  have h : census 1 1 (fun x => sumI (fun i => due L A b i x)) ≤ 4*capacity b*2^d := by
    apply Nat.le_trans _ (per_box w b)
    apply census_mono; intro x; apply sumI_mono; intro i
    exact Nat.mul_le_mul_right _ (r.valid b i x)
  have k := sumI_mono (companion w r b)
  rw [sumI_mul,←census_sumI 1 1 (due L A b),
    ←census_sumI 1 1 (fun i y => oddHit y b * allAt i (A b i) y)] at k
  simp only [sumI_mul] at k
  change census 1 1 (fun x => sumI (fun i => due L A b i x)) ≤ 4*touched A b at k
  rw [Nat.mul_assoc] at h
  unfold quota; omega

private theorem item (f : Box d → Nat) (m : b ∈ B) : f b ≤ total B f := by
  induction B with
  | nil => contradiction
  | cons c C ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with h|h
    · rw [h]; omega
    have := ih h; omega

theorem point_routed (w : Five L) (h : Routing L B A) (x : Window d) :
    atRisk L x * load L x ≤ 2*total B (fun b => sumI (fun i => due L A b i x)) := by
  by_cases n : atRisk L x = 1 ∧ load L x ≠ 0
  case neg =>
    have c := atRisk_bin L x
    have e : atRisk L x = 0 ∨ load L x = 0 := by omega
    rcases e with e|e <;> simp [e]
  rw [n.1,Nat.one_mul]
  have t := star_cap L x; have q := cap w x
  have s := size_spec w n.2
  have low : load L x ≤ 2*((3+crowd L x)*stars L x) := by
    rw [bill_size w,ite_eq_left s.1]
    have a : crowd L x = 4 ∨ crowd L x = 5 := by omega
    rcases a with a|a <;> rw [a] at t ⊢ <;> simp <;> omega
  have f (i : Fin d) : (3+crowd L x)*primary L x i ≤ total B (fun b => due L A b i x) := by
    by_cases e : primary L x i = 0
    · simp [e]
    obtain ⟨b,m,u⟩ := h.full i x ⟨n.1,n.2,e⟩
    apply Nat.le_trans _ (item _ m)
    obtain ⟨p,z,l⟩ := site ⟨n.1,n.2,e⟩
    simp [primary,z,l,vote,p,due,u]
  have g := sumI_mono f
  rw [sumI_mul,sumI_swap B (fun i b => due L A b i x)] at g
  exact Nat.le_trans low (Nat.mul_le_mul_left 2 g)


theorem routed (cov : Double L) (w : Five L) (r : Routing L B A) :
    1080*4^d + 104*census 1 1 (single L) + 9*residual L ≤
      1080*(2^d*L.length) + 72*total B (quota A) := by
  have u := census_mono 1 1 (point_routed w r)
  rw [census_mul,census_total 1 1 B (fun x b => sumI (fun i => due L A b i x))] at u
  have p := total_le B (fun b => census 1 1 (fun x => sumI (fun i => due L A b i x)))
    (fun b => 4 * quota A b) (fun b _ => quota_bound w r b)
  rw [total_scale B (quota A)] at p
  have a := settlement cov w
  unfold subtotal at a
  omega

theorem strict_routed (cov : Double L) (w : Five L) (r : Routing L B A) :
    15*4^d < total B (quota A) + 15*(2^d*L.length) := by
  have := routed cov w r
  have := compulsory cov; omega

end Ternary.Active.Refine.Foot.Offset.Carrier.FF
