import Ternary.VaultMultiFibre

/-! Reserve contested targets for the first fibre. Charge only earlier
crossings which actually hit a heavy window. -/
namespace Ternary.Vault
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable (P : Fin n → Window d → Prop)

def first (i : Fin n) (x : Window d) := P i x ∧ ∀ j, j < i → ¬ P j x

theorem exclusive : Separate (first P) := by
  intro i j x a b
  have s : ¬i < j := fun e => b.2 i e a.1
  have t : ¬j < i := fun e => a.2 j e b.1
  omega

def crossing (L : List (Box d)) (i j : Fin n) (y : Window d) :=
  j < i ∧ P i y ∧ P j y ∧ 4 ≤ count L y

noncomputable def loss (L : List (Box d)) (i : Fin n) :=
  sumI fun j => if ∃ y, crossing P L i j y then 1 else 0

theorem count_lost (L : List (Box d)) (i : Fin n) :
    fund (P i) (dark L) ≤ fund (first P i) (dark L) +
      sumI (fun j => fund (crossing P L i j) (fun _ => 1)) := by
  unfold fund
  rw [←census_sumI,←census_add]
  apply census_mono;intro y
  by_cases h : P i y ∧ 4 ≤ count L y
  case neg =>
    by_cases p : P i y
    · have a : ¬4 ≤ count L y := fun e => h ⟨p,e⟩
      simp [a,dark]
    simp [p]
  by_cases e : ∃ j, j < i ∧ P j y
  · obtain ⟨j,b,q⟩ := e
    have f : crossing P L i j y := ⟨b,h.1,q,h.2⟩
    have u := sumI_ge (fun k => if crossing P L i k y then 1 else 0) j
    rw [ite_eq_left f] at u
    simp only [h.1,dark,h.2,ite_true]
    omega
  have u : first P i y := ⟨h.1,fun j b q => e ⟨j,b,q⟩⟩
  simp [h.1,u]

variable {P} {z : Fin n → Window d} {i j : Fin n}

theorem loss_bound (w : Five L) (t : Index L z) (i : Fin n) :
    fund (stars L z i) (dark L) ≤
      fund (first (stars L z) i) (dark L) + loss (stars L z) L i := by
  refine Nat.le_trans (count_lost _ L i) (Nat.add_le_add (Nat.le_refl _) ?_)
  apply sumI_mono;intro j
  apply point_cap
  · intro x y a b
    exact singleton w t (Ne.symm (Fin.ne_of_lt a.1)) a.2.1.1 a.2.2.1.1
      b.2.1.1 b.2.2.1.1
  intro y a
  rw [ite_eq_left (show ∃ x, crossing (stars L z) L i j x from ⟨y,a⟩)]
  exact Nat.le_refl _

theorem loss_exterior (w : Five L) (t : Index L z) (i : Fin n) :
    loss (stars L z) L i ≤ sumI (fun j =>
      if j < i ∧ starOn L (z i) (z j) ∧ starOn L (z j) (z i) then 1 else 0) := by
  apply sumI_mono;intro j
  by_cases a : ∃ y, crossing (stars L z) L i j y
  · obtain ⟨y,b,p,q,_⟩ := a
    have e : j ≠ i := Fin.ne_of_lt b
    simp [b,exterior w t (Ne.symm e) p q.1,exterior w t e q p.1]
    split <;> omega
  simp [a]

noncomputable def frozen (L : List (Box d)) (P : Fin n → Window d → Prop) (y : Window d) :=
  if offPool P y then 1080 * dark L y else 0

noncomputable def ordinary_menu (L : List (Box d)) (P : Fin n → Window d → Prop) :=
  menu L (frozen L P)

theorem ordinary_safe (L : List (Box d)) (P : Fin n → Window d → Prop) :
    Safe L (ordinary_menu L P) := by
  apply menu_safe;intro y;unfold frozen;split <;> omega

theorem unspent (L : List (Box d)) (P : Fin n → Window d → Prop) (i : Fin n) :
    fund (first P i) (idle L (ordinary_menu L P)) = 1080 * fund (first P i) (dark L) := by
  unfold fund;rw [←census_mul]
  apply congrArg (census 1 1);funext y
  by_cases a : first P i y
  · have no : ¬ offPool P y := fun q => q ⟨i,a.1⟩
    have e : spend L (ordinary_menu L P) y = 0 := by
      have := menu_le L (frozen L P) y
      simpa [ordinary_menu,frozen,no] using this
    simp [a,idle,e]
  simp [a]

theorem stars_clear (h : Double L) (w : Five L) (t : Index L z)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, sources L z i x)
    (gain : Fin n → Nat)
    (cash : ∀ i, 420*fund (sources L z i) (fun _ => 1) + 60*fund (sources L z i) (peak L) +
      gain i + 1080*loss (stars L z) L i ≤
      420*fund (first (stars L z) i) (residue L) + 1080*fund (stars L z i) (dark L) +
      fund (sources L z i) (discount L (ordinary_menu L (stars L z)))) :
    720*4^d + 16*census 1 1 (single L) + base L +
      census 1 1 (refund L (ordinary_menu L (stars L z))) +
      fund (offPool (first (stars L z))) (bank L (ordinary_menu L (stars L z))) +
      sumI gain + 360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  apply local_settle h w (ordinary_safe _ _) (exclusive _) (separate t) covers gain
  intro i;rw [unspent]
  have := cash i
  have := loss_bound w t i;omega

theorem heavy_clear (h : Double L) (w : Five L) (t : Index L z)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, sources L z i x)
    (cash : ∀ i, 4*fund (sources L z i) (fun _ => 1) + 9*loss (stars L z) L i ≤
      9*fund (stars L z i) (dark L)) :
    720*4^d + 16*census 1 1 (single L) + base L +
      360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  have b (i) : fund (sources L z i) (peak L) ≤ fund (sources L z i) (fun _ => 1) := by
    apply census_mono;intro x
    by_cases p : sources L z i x
    · simp only [p,ite_true,peak];split <;> omega
    simp [p]
  have a := stars_clear h w t covers (fun _ => 0) (by
    intro i;have := cash i;have := b i;omega)
  omega

theorem heavy108 (h : Double L) (w : Five L) (t : Index L z)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, sources L z i x)
    (cash : ∀ i, 108 + loss (stars L z) L i ≤ fund (stars L z i) (dark L)) :
    720*4^d + 16*census 1 1 (single L) + base L +
      360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  apply heavy_clear h w t covers
  intro i;have := source_bound t i;have := cash i;omega

end Ternary.Vault
