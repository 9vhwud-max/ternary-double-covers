import Ternary.VaultMultiPool

/-! A transverse intersection is a single window. -/
namespace Ternary.Vault
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable {i j : Fin n} {k : Fin d} {z : Fin n → Window d}

def fibre (L : List (Box d)) (a x : Window d) :=
  ∀ k, HubBox.g L a k = 0 → axis x k = axis a k

def sources (L : List (Box d)) (z : Fin n → Window d) (i : Fin n) (x : Window d) :=
  fibre L (z i) x ∧ HubBox.g L x = HubBox.g L (z i) ∧ 18 < Junction.bill L x

def starOn (L : List (Box d)) (a y : Window d) :=
  ∃ k, Gold L k a ∧ axis y k = none

def stars (L : List (Box d)) (z : Fin n → Window d) (i : Fin n) (y : Window d) :=
  fibre L (z i) y ∧ starOn L (z i) y

structure Index (L : List (Box d)) (z : Fin n → Window d) : Prop where
  expensive : ∀ i, 18 < Junction.bill L (z i)
  distinct : ∀ i j, HubBox.g L (z i) = HubBox.g L (z j) → fibre L (z i) (z j) → i = j

theorem same_block (w : Five L) (e : 18 < Junction.bill L x) (p : Gold L k x) :
    HubBox.g L x = component L k := by
  have le (j) : HubBox.g L x j ≤ component L k j := by
    by_cases q : Gold L j x
    · simp [HubBox.g,q,component,linked (step_gold p).1 (step_gold q).1]
    simp [HubBox.g,q]
  have a : sumI (HubBox.g L x) = 5 := (Junction.large_full e).1
  exact funext (full_sum le (Nat.le_antisymm (sumI_mono le) (by have := w k;omega)))

theorem ordinary (q : sources L z i x) :
    SpanT.area (HubBox.g L (z i)) (axis (z i)) x := by
  intro k;split
  · exact q.1 k (by assumption)
  rename_i b
  have p : Gold L k x := by
    apply Classical.byContradiction;intro t;apply b;rw [←q.2.1];simp [HubBox.g,t]
  intro u
  have m := (step_gold p).2
  rw [←u,put_back] at m
  have := (Junction.branches (by have := q.2.2;omega : Junction.bill L x ≠ 0)).1.1
  omega

theorem source_bound (t : Index L z) (i : Fin n) :
    fund (sources L z i) (fun _ => 1) ≤ 243 := by
  apply ordinary_cap _ (HubBox.g L (z i)) (axis (z i))
  · intro k;unfold HubBox.g;split <;> omega
  · exact (Junction.large_full (t.expensive i)).1
  · intro x q;exact ordinary q

theorem same_key (t : Index L z) (p : fibre L (z i) x) (q : fibre L (z j) x)
    (e : HubBox.g L (z i) = HubBox.g L (z j)) : i = j := by
  apply t.distinct _ _ e
  intro k a
  exact (q k (e ▸ a)).symm.trans (p k a)

theorem separate (t : Index L z) : Separate (sources L z) := by
  intro i j x a b
  exact same_key t a.1 b.1 (a.2.1.symm.trans b.2.1)

theorem transverse (w : Five L) (t : Index L z) (ne : i ≠ j)
    (p : fibre L (z i) x) (q : fibre L (z j) x)
    (a : Gold L k (z i)) : HubBox.g L (z j) k = 0 := by
  by_cases b : Gold L k (z j)
  · exact False.elim (ne (same_key t p q
      ((same_block w (t.expensive i) a).trans (same_block w (t.expensive j) b).symm)))
  simp [HubBox.g,b]

private theorem ext_row (x y : Window d) (h : ∀ i, axis x i = axis y i) : x = y := by
  induction d with
  | zero => rfl
  | succ n ih => exact Prod.ext (h 0) (ih x.2 y.2 (fun j => h j.succ))

theorem singleton (w : Five L) (t : Index L z) (ne : i ≠ j)
    (p : fibre L (z i) x) (q : fibre L (z j) x)
    (u : fibre L (z i) y) (v : fibre L (z j) y) : x = y := by
  apply ext_row;intro k
  by_cases a : Gold L k (z i)
  · have b := transverse w t ne p q a
    exact (q k b).trans (v k b).symm
  have b : HubBox.g L (z i) k = 0 := by simp [HubBox.g,a]
  exact (p k b).trans (u k b).symm

theorem exterior (w : Five L) (t : Index L z) (ne : i ≠ j)
    (p : stars L z i x) (q : fibre L (z j) x) : starOn L (z i) (z j) := by
  obtain ⟨k,a,b⟩ := p.2
  exact ⟨k,a,(q k (transverse w t ne p.1 q a)).symm.trans b⟩

theorem no_cross (w : Five L) (t : Index L z)
    (e : ∀ i j, i ≠ j → starOn L (z i) (z j) → ¬ starOn L (z j) (z i)) :
    Separate (stars L z) := by
  intro i j x p q;apply Classical.byContradiction;intro ne
  exact e i j ne (exterior w t ne p q.1) (exterior w t (Ne.symm ne) q p.1)

private theorem point_mass (x : Window d) :
    census 1 1 (fun y => if y=x then 1 else 0) = 1 := by
  have eq (x y : Window d) : Shell (fun _ => 0) y x ↔ y=x := by
    constructor
    · intro h;apply ext_row;intro i
      have q := h i
      simp only [slot,show (0:Nat) ≠ 1 by decide,ite_false] at q;exact q.symm
    rintro rfl i; simp [slot]
  have t := card_shell (fun _ => 0) x
  unfold shell at t
  simp only [eq,sumI_zero,Nat.pow_zero] at t
  exact Nat.le_antisymm t (delta x)

theorem point_cap (P : Window d → Prop) (f : Window d → Nat)
    (uniq : ∀ x y, P x → P y → x = y) (c : Nat) (bound : ∀ x, P x → f x ≤ c) :
    fund P f ≤ c := by
  by_cases ex : ∃ x, P x
  case neg =>
    have no (x) : ¬ P x := fun p => ex ⟨x,p⟩
    simp [fund,no,census_const]
  obtain ⟨x,p⟩ := ex
  refine Nat.le_trans (show fund P f ≤ c * census 1 1 (fun y => if y=x then 1 else 0) from ?_)
    (by rw [point_mass,Nat.mul_one];exact Nat.le_refl c)
  rw [←census_mul]
  apply census_mono;intro y
  by_cases q : P y
  · rw [uniq y x q p];simpa [p] using bound x p
  simp [q]

end Ternary.Vault
