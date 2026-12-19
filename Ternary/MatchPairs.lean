import Ternary.JointParity

/-!
# Sharp rank-two rigidity at rank-one cost three

Each non-central coordinate chooses an outgoing incidence.  A singly
chosen pair costs at least three; a doubly chosen one costs at least
four.  Consequently equality in the rank-two bound forces a perfect
matching on the non-central coordinates.
-/
namespace Ternary.Joint
open Lower Chart
variable {d : Nat}

private theorem odd_term (p : Fin d → Nat) (h : sumI p % 2 = 1) :
    ∃ j, p j % 2 = 1 := by
  induction d with
  | zero => simp [sumI] at h
  | succ n ih =>
    rw [sumI] at h
    by_cases e : p 0 % 2 = 1
    · exact ⟨0,e⟩
    · obtain ⟨j,hj⟩ := ih (fun j => p j.succ) (by omega)
      exact ⟨j.succ,hj⟩

theorem target {L : List (Box d)} (h : Double L) (ha : C L 0 = 0)
    {s : Fin d} (hs : Xi L s = 3) (ho : ∀ i, i ≠ s → Xi L i = 0)
    (i : Fin d) (hi : i ≠ s) :
    ∃ j, i ≠ j ∧ 3 ≤ Xij L i j ∧ (j ≠ s → arrow L i j) := by
  by_cases b : 3 ≤ Xij L i s
  · exact ⟨s,hi,b,fun h => (h rfl).elim⟩
  have v0 : ∃ v, Y L i s v % 2 ≠ 1 := by
    apply Classical.byContradiction
    intro e
    have lb (v : Fin 3) : 3 ≤ Y L i s v := by
      have ht : Y L i s v % 2 = 1 :=
        Classical.byContradiction (fun q => e ⟨v,q⟩)
      have := Y_ne_one h ha i (ho i hi) s v
      omega
    have hy := Y_sum L i s hi
    rw [sum3] at hy
    have := lb 0
    have := lb 1
    have := lb 2
    omega
  obtain ⟨v,hv⟩ := v0
  obtain ⟨j,hj⟩ := odd_term _ (odd_row h ha i (ho i hi) v)
  have js : j ≠ s := by intro e; subst j; contradiction
  have ij : i ≠ j := by intro e; subst j; simp [Y,total_const] at hj
  have p : arrow L i j := ⟨v,hj⟩
  exact ⟨j,ij,arrow_cost h ha ij (ho i hi) (ho j js) p,fun _ => p⟩

private def unit (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  if i = s then 0 else if j = f i then 1 else 0

private theorem transpose {m : Nat} (a : Fin d → Fin m → Nat) :
    sumI (fun i => sumI (a i)) = sumI (fun j => sumI (fun i => a i j)) := by
  induction d with
  | zero => simp [sumI,sumI_zero]
  | succ d ih =>
    rw [sumI,ih (fun i => a i.succ)]
    conv => rhs; arg 1; ext j; rw [sumI]
    rw [sumI_add]

private theorem amount (s : Fin d) (f : Fin d → Fin d) :
    sumI (fun i => sumI (unit s f i)) = d-1 := by
  have hc (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumI,ih]; omega
  have e : (fun i => sumI (unit s f i) + (if i=s then 1 else 0)) = fun _ => 1 := by
    funext i; by_cases h : i=s
    · unfold unit; simp [h,sumI_zero]
    · unfold unit; simp [h,sumI_delta]
  have := congrArg sumI e
  rw [sumI_add,sumI_delta,hc] at this
  omega

private theorem pointwise {f g : Fin d → Nat}
    (h : ∀ i, f i ≤ g i) (hs : sumI f = sumI g) (i : Fin d) : f i = g i := by
  have t := sumI_mono (fun j => show f j + (g i - f i)*(if j=i then 1 else 0) ≤ g j by
    by_cases hj : j=i
    · subst j; have := h i; simp; omega
    · simpa [hj] using h j)
  rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at t
  have := h i
  omega

/-- Every non-central coordinate is matched to exactly one other one,
and those pairs exhaust the rank-two support. -/
def Matching (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) : Prop :=
  (∀ i, f (f i) = i) ∧ (∀ i, f i = i ↔ i = s) ∧
    (∀ i j, Xij L i j = if i ≠ s ∧ j = f i then 4 else 0)

theorem matching_bound {L : List (Box d)} (h : Double L) (ha : C L 0 = 0)
    {s : Fin d} (hs : Xi L s = 3) (ho : ∀ i, i ≠ s → Xi L i = 0) :
    2*(d-1) ≤ C L 2 ∧
      (C L 2 = 2*(d-1) → ∃ f : Fin d → Fin d, Matching L s f) := by
  have pick (i : Fin d) :
      ∃ j, (i=s → j=s) ∧ (i≠s → i≠j ∧ 3 ≤ Xij L i j ∧ (j≠s → arrow L i j)) := by
    by_cases hi : i = s
    · exact ⟨s,fun _ => rfl,fun hn => (hn hi).elim⟩
    · obtain ⟨j,hj⟩ := target h ha hs ho i hi
      exact ⟨j,fun e => (hi e).elim,fun _ => hj⟩
  let f (i : Fin d) := Classical.choose (pick i)
  have spec (i : Fin d) := Classical.choose_spec (pick i)
  change ∀ i, (i=s → f i=s) ∧
    (i≠s → i≠f i ∧ 3 ≤ Xij L i (f i) ∧ (f i≠s → arrow L i (f i))) at spec
  have task (i j : Fin d) (hp : unit s f i j ≠ 0) :
      i ≠ s ∧ j = f i ∧ i ≠ j ∧ 3 ≤ Xij L i j ∧ (j ≠ s → arrow L i j) := by
    have hi : i ≠ s := by intro e; simp [unit,e] at hp
    have hj : j = f i := by
      apply Classical.byContradiction; intro e; simp [unit,e] at hp
    subst j
    exact ⟨hi,rfl,(spec i).2 hi⟩
  let bill (i j : Fin d) := 2*(unit s f i j + unit s f j i)
  have pay (i j : Fin d) :
      bill i j ≤ Xij L i j ∧ (bill i j = Xij L i j → unit s f i j = unit s f j i) := by
    have one (i j : Fin d) : unit s f i j ≤ 1 := by unfold unit; grind
    have := one i j
    have := one j i
    unfold bill
    by_cases a : unit s f i j = 0
    · by_cases b : unit s f j i = 0
      · omega
      · have t := (task j i b).2.2.2.1
        rw [Xij_symm] at t; omega
    · obtain ⟨hi,_,ij,c,p⟩ := task i j a
      by_cases b : unit s f j i = 0
      · omega
      obtain ⟨hj,_,_,_,q⟩ := task j i b
      have := both_cost h ha ij (ho i hi) (ho j hj) (p hj) (q hi)
      omega
  have row (i : Fin d) := sumI_mono (fun j => (pay i j).1)
  have total := sumI_mono row
  have charge : sumI (fun i => sumI (bill i)) = 4*(d-1) := by
    simp only [bill,sumI_mul,sumI_add,← transpose (unit s f),amount]
    omega
  rw [charge,sum_Xij] at total
  refine ⟨by omega,?_⟩
  intro he
  have exact_bill (i j : Fin d) : bill i j = Xij L i j := by
    apply pointwise (fun j => (pay i j).1)
    apply pointwise row
    rw [charge,sum_Xij,he]; omega
  have flipped (i j : Fin d) := (pay i j).2 (exact_bill i j)
  refine ⟨f,?_,?_,?_⟩
  · intro i
    by_cases hi : i=s
    · subst i; rw [(spec s).1 rfl,(spec s).1 rfl]
    · have u : unit s f (f i) i ≠ 0 := by rw [← flipped]; simp [unit,hi]
      exact (task _ _ u).2.1.symm
  · intro i
    constructor
    · intro e; exact Classical.byContradiction (fun hi => ((spec i).2 hi).1 e.symm)
    · intro e; rw [(spec i).1 e,e]
  · intro i j
    rw [← exact_bill]
    unfold bill
    rw [← flipped i j]
    by_cases hi : i=s
    · simp [unit,hi]
    · by_cases hj : j=f i <;> simp [unit,hi,hj]

theorem matching {L : List (Box d)} (h : Double L) (ha : C L 0 = 0)
    (hb : C L 1 = 3) (hc : C L 2 = 2*(d-1)) :
    ∃ s : Fin d, Xi L s = 3 ∧ (∀ i, i ≠ s → Xi L i = 0) ∧
      ∃ f : Fin d → Fin d, Matching L s f := by
  obtain ⟨s,hs,ho⟩ := star h ha hb
  exact ⟨s,hs,ho,(matching_bound h ha hs ho).2 hc⟩

end Ternary.Joint
