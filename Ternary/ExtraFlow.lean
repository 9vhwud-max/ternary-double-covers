import Ternary.FlowGainFrame
import Ternary.CarrierCatalogue

/-! Peripheral interference: a third exterior feedback direction is allowed.
Only backward crossings supported by the same two light carriers will be
billed; heavy ones are absorbed in the actual tariff. -/
namespace Ternary.Active.Refine.Cascade.Flow.Extra
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}


open SupportCode Foot Foot.Offset
variable {M : Fin d → Window d → Nat}

def Distinct (r : Fin d → Nat) := ∀ i j, i ≠ j → r i ≠ r j

/-- Removing at most one more direction per rank leaves no backward edge. -/
def OneMore (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat) :=
  ∀ k, A k → ∃ s, ∀ i j, A i → A j → ¬ C i → ¬ C j →
    rank L i = rank L k → rank L j = rank L k → i ≠ s → j ≠ s →
    r j < r i → ¬ changes L i j

def Three (L : List (Box d)) (A C : Fin d → Prop) :=
  ∀ i, A i → sumI (member L A (fun j => ¬ C j) i) ≤ 3

def Sink (L : List (Box d)) (A : Fin d → Prop) :=
  ∀ i j, ¬ A i → A j → ¬ changes L i j

def Quiet (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  Sink L A ∨ ∀ i, ¬ A i → count L (put x i none) = 0 → Y L A (put x i none) ≠ 1

def Safe (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat) :=
  (∀ x, edges L A C r x ≤ 2) ∨ ((∀ x, edges L A C r x ≤ 3) ∧
    ∀ x, 3 ≤ edges L A C r x → Quiet L A x)

theorem exists_free (nz : edges L A C r x ≠ 0) : ∃ i, Free L A C r i x := by
  apply Classical.byContradiction; intro no
  have f : edge L A C r x = fun _ => 0 := by
    funext i; exact ite_eq_right (fun p => no ⟨i,p⟩)
  simp [edges,f,sumI_zero] at nz

theorem feedback (inj : Distinct r) (o : OneMore L A C r) : Safe L A C r := by
  left; intro x
  by_cases z : edges L A C r x = 0
  · omega
  obtain ⟨k,u⟩ := exists_free z
  obtain ⟨s,f⟩ := o k u.1.1.1
  obtain ⟨i,t⟩ : ∃ i, ∀ j, Free L A C r j x → j ≠ s → j = i := by
    by_cases e : ∃ i, Free L A C r i x ∧ i ≠ s
    · obtain ⟨i,p,v⟩ := e
      refine ⟨i,?_⟩
      intro j q w
      apply Classical.byContradiction; intro h
      rcases Nat.lt_or_gt_of_ne (inj j i h) with b|b
      · exact f i j p.1.1.1 q.1.1.1 p.2.1 q.2.1 (equal u.1 p.1) (equal u.1 q.1) v w b
          (Flow.overlap p q b)
      exact f j i q.1.1.1 p.1.1.1 q.2.1 p.2.1 (equal u.1 q.1) (equal u.1 p.1) w v b
        (Flow.overlap q p b)
    exact ⟨k,fun j p v => (e ⟨j,p,v⟩).elim⟩
  have row (j) : edge L A C r x j ≤ (if j=s then 1 else 0) + (if j=i then 1 else 0) := by
    by_cases p : Free L A C r j x
    · by_cases h : j=s
      · rw [edge,ite_eq_left p,ite_eq_left h]; omega
      rw [edge,ite_eq_left p,ite_eq_left (t j p h)]; omega
    simp [edge,p]
  have b := sumI_mono row
  rw [sumI_add,sumI_delta,sumI_delta] at b
  exact b

theorem residual (h : Three L A C)
    (s : ∀ x, 3 ≤ edges L A C r x → Quiet L A x) : Safe L A C r := by
  refine Or.inr ⟨?_,s⟩; intro x
  by_cases z : edges L A C r x = 0
  · omega
  obtain ⟨k,u⟩ := exists_free z
  apply Nat.le_trans _ (h k u.1.1.1)
  apply sumI_mono
  intro i
  by_cases p : Free L A C r i x
  · simp [edge,p,member,p.1.1.1,p.2.1,equal u.1 p.1]
  simp [edge,p]

theorem terminal (h : Three L A C) (s : Sink L A) (r : Fin d → Nat) : Safe L A C r :=
  residual h (fun _ _ => Or.inl s)

private theorem no_two (f : Cut → Nat) (cap : ∀ u, 2*f u ≤ sum4 f ∧ f u % 2 = 0)
    (mod : sum4 f % 4 = 2) (a b : Cut) (ha : f a = 0) (hb : f b = 0) : a = b := by
  have := cap none; have := cap (some 0); have := cap (some 1); have := cap (some 2)
  have cuts (u : Cut) : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by
    cases u with
    | none => simp
    | some q => simp; omega
  simp only [sum4,sum3] at *
  rcases cuts a with rfl|rfl|rfl|rfl <;> rcases cuts b with rfl|rfl|rfl|rfl <;> first | rfl | omega

private theorem split_live (h : Double L) (a : Live L A i x) (p : count L x = 2) :
    ∃ b ∈ L, ∃ c ∈ L, oddHit x b = 1 ∧ oddHit x c = 1 ∧ axis b i ≠ axis c i := by
  obtain ⟨b,m,hb⟩ : ∃ b ∈ L, oddHit x b = 1 := by
    apply Classical.byContradiction; intro no
    have q : count L x ≤ total L (fun _ => 0) := by
      apply total_le; intro b m
      have z : oddHit x b ≠ 1 := fun e => no ⟨b,m,e⟩
      unfold oddHit at *; omega
    rw [total_const] at q; omega
  apply Classical.byContradiction; intro no
  have same (c) (n : c ∈ L) (hc : oddHit x c = 1) : axis b i = axis c i :=
    Classical.byContradiction (fun ne => no ⟨b,m,c,n,hb,hc,ne⟩)
  obtain ⟨R,f⟩ := remove_hits L b x i hb same
  have e := Corner.odd_parity x b i
  have cap (u) : 2*count R (put x i u) ≤ allAt i (count R) x ∧ count R (put x i u) % 2 = 0 := by
    have g := (on_line h i x u).2
    rw [f,p] at g
    exact ⟨doubled R i x u,by omega⟩
  have line := Corner.line_mod h x i
  rw [a.1.2.1] at line
  have rem : allAt i (count R) x % 4 = 2 := by
    simp only [allAt,sum4,sum3,f,p] at line e ⊢; omega
  obtain ⟨v,z⟩ := a.2
  have old : count R (put x i (axis x i)) = 0 := by
    have q := f (axis x i); rw [put_back,p,hb] at q; rw [put_back]; omega
  have new : count R (put x i v) = 0 := by rw [f] at z; omega
  have eq := no_two (fun u => count R (put x i u)) cap rem _ _ old new
  rw [←eq,put_back,p] at z; contradiction


private theorem anchor {t : Box d} (i : Fin d) (m : t ∈ Carrier.atPoint L x) :
    t ∈ carriers L i x := by
  obtain ⟨u,e⟩ := Carrier.marked.mp m
  exact carried (u:=axis x i) u (by rw [put_back,e])

/-- The extra occurrence is not a member of the light pair. -/
private theorem outer_third (cov : Double L) (p : Live L A i x) (n : count L x = 2) :
    ∃ t ∈ carriers L i x, oddHit x t = 0 := by
  apply Classical.byContradiction; intro no
  have e : carriers L i x = Carrier.atPoint L x := by
    have same (M : List (Box d)) (sub : ∀ t ∈ M, t ∈ L) :
        carriers M i x = Carrier.atPoint M x := by
      induction M with
      | nil => rfl
      | cons t M ih =>
        have m := sub t (by simp)
        have row := ih (fun v k => sub v (List.mem_cons_of_mem _ k))
        have iff : meets i x t = true ↔ oddHit x t = 1 := by
          constructor
          · intro a
            have nz : oddHit x t ≠ 0 := fun z => no ⟨t,List.mem_filter.mpr ⟨m,a⟩,z⟩
            unfold oddHit at *; omega
          intro a
          exact (List.mem_filter.mp (anchor i (Carrier.marked.mpr ⟨m,a⟩))).2
        unfold carriers Carrier.atPoint at *
        simp only [List.filter_cons,iff,decide_eq_true_eq,row]
    exact same L (fun _ a => a)
  have h := Corner.line_mod cov x i
  rw [p.1.2.1,carrier_sum,e,Carrier.point_size,n] at h; contradiction




theorem differs {b c : Box d} (cov : Double L) (m : count L x = 2)
    (t : Carrier.atPoint L x = [b,c]) (e : Live L A i x) : axis b i ≠ axis c i := by
  obtain ⟨r,u,s,v,y,g,w⟩ := split_live cov e m
  have f := Carrier.marked.mpr ⟨u,y⟩
  have h := Carrier.marked.mpr ⟨v,g⟩
  simp only [t,List.mem_cons] at f h
  grind

def Back (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat) (x : Window d) :=
  ∃ i j b c, Free L A C r i x ∧ Free L A C r j x ∧ r j < r i ∧
    rank L j = rank L i ∧ changes L i j ∧
    (∃ v, count L (put x i v) = 0 ∧ centers L A C (put x i v) = 0 ∧
      field L j (put x i v) % 2 = 0) ∧
    Carrier.atPoint L x = [b,c] ∧ axis b i ≠ axis c i ∧ axis b j ≠ axis c j ∧
    ∃ t ∈ L, ∃ u ∈ L, t ≠ u ∧ Gap x t i ∧ Gap x u j

theorem crossing (cov : Double L) (inj : Distinct r) (m : count L x = 2)
    (two : 2 ≤ edges L A C r x) : Back L A C r x := by
  obtain ⟨i,j,p,q,lt⟩ : ∃ i j, Free L A C r i x ∧ Free L A C r j x ∧ r j < r i := by
    obtain ⟨i,p⟩ := exists_free (show edges L A C r x ≠ 0 by omega)
    obtain ⟨j,q,h⟩ : ∃ j, Free L A C r j x ∧ j ≠ i := by
      apply Classical.byContradiction; intro no
      have row (j) : edge L A C r x j ≤ if j=i then 1 else 0 := by
        by_cases v : Free L A C r j x
        · have t : j=i := Classical.byContradiction fun e => no ⟨j,v,e⟩
          rw [edge,ite_eq_left v,ite_eq_left t]; omega
        simp [edge,v]
      have b := sumI_mono row
      rw [sumI_delta] at b
      unfold edges at two; omega
    rcases Nat.lt_or_gt_of_ne (inj j i h) with t|t
    · exact ⟨i,j,p,q,t⟩
    exact ⟨j,i,q,p,t⟩
  obtain ⟨b,c,t⟩ := Carrier.two m
  have gap (k : Fin d) (e : Live L A k x) : ∃ t ∈ L, Gap x t k := by
    obtain ⟨u,nu,gu⟩ := outer_third cov e m
    have hu := List.mem_filter.mp nu
    have uu := in_line hu.2 (axis x k)
    rw [put_back,gu] at uu
    exact ⟨u,hu.1,uu.symm,fun l ne => transverse nu ne⟩
  obtain ⟨a,u,ha⟩ := gap i p.1
  obtain ⟨b',v,hb⟩ := gap j q.1
  refine ⟨i,j,b,c,p,q,lt,equal p.1 q.1,Flow.overlap p q lt,?_,t,
    differs cov m t p.1,differs cov m t q.1,a,u,b',v,?_,ha,hb⟩
  · obtain ⟨v,z,c₀,first⟩ := p.2.2
    refine ⟨v,z,c₀,?_⟩
    have off : field L j (put x i v) % 2 ≠ 1 := by
      intro g
      have e : First L A j (put x i v) :=
        ⟨q.1.1.1,g,fun k a o => by rw [equal p.1 q.1]; exact (moved p.1 v).1.2.2 k a o⟩
      exact Nat.not_le_of_lt lt (first j (at_hole e z))
    omega
  intro h
  have e : i ≠ j := fun eq => by subst i; omega
  have atj := ha.2 j e
  rw [h,hb.1] at atj; contradiction

end Ternary.Active.Refine.Cascade.Flow.Extra
