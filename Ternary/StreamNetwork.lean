import Ternary.StreamSupport

/-! Co-marking graphs with no cap on the component size. We need only
one connected family of short pairs, chosen separately in each rank. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode Foot.Offset.Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d} {r : Nat}
  {A : List (Box d)} {D : List (Box d × Box d)}

def Linked (A : List (Box d)) (D : List (Box d × Box d)) : Prop :=
  (∀ e ∈ D, e.1 ∈ A ∧ e.2 ∈ A) ∧
  ∀ f : Box d → Prop, (∀ e ∈ D, f e.1 ↔ f e.2) → ∀ b ∈ A, ∀ c ∈ A, f b → f c

noncomputable def price (L : List (Box d)) (r : Nat) (e : Box d × Box d) :=
  sumI (ends L r e.1 e.2)

private theorem cost_le {α : Type} (T : List α) (f : α → Nat) (a : α) (m : a ∈ T) :
    f a ≤ total T f := by
  induction T with
  | nil => contradiction
  | cons b t ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with e|v
    · rw [e]; omega
    have := ih v; omega

private theorem pair_source (p : pairMarks L i x ≠ 0) :
    ∃ b ∈ atPoint L x, isPair (axis b i) = 1 := by
  apply Classical.byContradiction; intro no
  have h : pairMarks L i x ≤ total (atPoint L x) (fun _ => 0) := by
    rw [mark_count]
    apply total_le; intro b m
    have u : isPair (axis b i) ≠ 1 := fun e => no ⟨b,m,e⟩
    cases j : axis b i <;> simp [j,isPair] at u ⊢
  rw [total_const] at h; omega

private theorem crossing (cov : Double L) (p : Uses L r i x)
    (m : pairMarks L i x ≠ 0) (u : Linked (atPoint L x) D) :
    ∃ e ∈ D, axis e.1 i ≠ axis e.2 i ∧ 1 ≤ isPair (axis e.1 i) + isPair (axis e.2 i) := by
  obtain ⟨a,ha,e⟩ := pair_source m
  apply Classical.byContradiction; intro no
  have f : ∀ y ∈ D, axis y.1 i = axis a i ↔ axis y.2 i = axis a i := by
    intro y w
    constructor
    · intro h; apply Classical.byContradiction; intro h'
      exact no ⟨y,w,by rw [h]; exact Ne.symm h',by rw [h,e]; omega⟩
    · intro h; apply Classical.byContradiction; intro h'
      exact no ⟨y,w,by rw [h]; exact h',by rw [h,e]; omega⟩
  have allSame := u.2 (fun b => axis b i = axis a i) f a ha
  have pos : count L x ≠ 0 := by have := partition L i x; omega
  obtain ⟨b,h,c,k,t,v,n⟩ := split_marks cov p pos
  exact n ((allSame b (Foot.Offset.Carrier.marked.mpr ⟨h,t⟩) rfl).trans (allSame c (Foot.Offset.Carrier.marked.mpr ⟨k,v⟩) rfl).symm)

private theorem endpoint (cov : Double L) (u : Linked (atPoint L x) D) (r : Nat) (i : Fin d) :
    bill L r i x ≤ total D (fun e => ends L r e.1 e.2 i) := by
  by_cases p : Uses L r i x
  · by_cases m : pairMarks L i x = 0
    · simp [bill,p,paid,m]
    obtain ⟨e,w,n,h⟩ := crossing cov p m u
    refine Nat.le_trans ?_ (cost_le D (fun e => ends L r e.1 e.2 i) e w)
    simp only [bill,ite_eq_left p,ends,ite_eq_left (And.intro p.1 n),paid]
    split
    · rename_i z
      have g (b) (a : b ∈ atPoint L x) : isPair (axis b i) = 1 := by
        obtain ⟨q,t⟩ := Foot.Offset.Carrier.marked.mp a
        exact Foot.Offset.Carrier.side z (Foot.carried (u:=axis x i) q (by rw [put_back,t]))
      rw [g _ (u.1 e w).1,g _ (u.1 e w).2]; omega
    omega
  simp [bill,p]

theorem network (cov : Double L) (u : Linked (atPoint L x) D) (r : Nat) :
    pressure L r x ≤ total D (price L r) := by
  have a := sumI_mono (endpoint cov u r)
  refine Nat.le_trans a (Nat.le_of_eq ?_)
  clear a u
  induction D with
  | nil => simp [sumI_zero]
  | cons b t ih =>
    simp only [total_cons,sumI_add,price] at ih ⊢
    rw [ih]

theorem trees (cov : Double L)
    (p : ∀ x, count L x ≠ 0 → ∀ r, ∃ D, Linked (atPoint L x) D ∧
      total D (price L r) ≤ 6 * (count L x - 1)) : 2^d ≤ L.length := by
  apply small_support cov
  intro r x
  by_cases z : count L x = 0
  · rw [vanishes z]; exact Nat.zero_le _
  obtain ⟨D,u,b⟩ := p x z r
  exact Nat.le_trans (network cov u r) b

private theorem hub (a : Box d) (A : List (Box d)) :
    Linked (a :: A) (A.map (fun c => (a,c))) := by
  constructor
  · intro e m; obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
    simp [h]
  intro f u
  have p (c) (h : c ∈ a::A) : f a ↔ f c := by
    rcases List.mem_cons.mp h with rfl|m
    · rfl
    exact u (a,c) (List.mem_map.mpr ⟨c,m,rfl⟩)
  intro b t c v e; exact (p c v).mp ((p b t).mpr e)

theorem every_pair (cov : Double L)
    (p : ∀ x, ∀ b ∈ atPoint L x, ∀ c ∈ atPoint L x, ∀ r, sumI (ends L r b c) ≤ 6) :
    2^d ≤ L.length := by
  apply trees cov
  intro x z r
  rw [←point_size] at z ⊢
  cases t : atPoint L x with
  | nil => rw [t] at z; contradiction
  | cons a A =>
    let D := A.map (fun c => (a,c))
    refine ⟨D,hub a A,?_⟩
    have e : total D (price L r) ≤ total D (fun _ => 6) := by
      apply total_le; intro y m
      obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
      exact p x a (by simp [t]) c (by simp [t,h]) r
    simpa [D,total_const] using e

end Ternary.Active.Refine.Stream
