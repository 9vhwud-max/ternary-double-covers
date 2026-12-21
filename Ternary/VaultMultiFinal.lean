import Ternary.VaultMultiLoss
import Ternary.VaultPackPlane

/-! Rank-selected targets need no collision tax, even off the islands. -/
namespace Ternary.Vault
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable {z : Fin n → Window d} {i j : Fin n}

theorem source54 (h : Double L) (w : Five L) (t : Index L z) (i : Fin n) :
    fund (sources L z i) (fun _ => 1) ≤ 54 := by
  apply vault_plane h w _ (HubBox.g L (z i)) (axis (z i))
  · intro k;unfold HubBox.g;split <;> omega
  · exact (Junction.large_full (t.expensive i)).1
  · exact fun _ q => ordinary q
  · exact fun _ q => q.2.2
  intro x q k g
  rw [←q.2.1];simp [HubBox.g,g]

theorem heavy24 (h : Double L) (w : Five L) (t : Index L z)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, sources L z i x)
    (cash : ∀ i, 24 + loss (stars L z) L i ≤ fund (stars L z i) (dark L)) :
    720*4^d + 16*census 1 1 (single L) + base L +
      360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  apply heavy_clear h w t covers
  intro i;have := source54 h w t i;have := cash i;omega

def chosen (L : List (Box d)) (z : Fin n → Window d) (i : Fin n) (y : Window d) :=
  fibre L (z i) y ∧ ∃ k, Gold L k (z i) ∧ selected L (rank L) k y

theorem chosen_sep (w : Five L) (t : Index L z) : Separate (chosen L z) := by
  rintro i j y ⟨p,k,a,u⟩ ⟨q,l,b,v⟩
  have e := same_component (Nat.le_antisymm (u.2 l v.1) (v.2 k u.1))
  have s : HubBox.g L (z i) l = 1 := by
    rw [same_block w (t.expensive i) a];exact ite_eq_left e
  have g : Gold L l (z i) := by
    by_cases f : Gold L l (z i)
    · exact f
    simp [HubBox.g,f] at s
  exact same_key t p q
    ((same_block w (t.expensive i) g).trans (same_block w (t.expensive j) b).symm)

theorem walking {k : Fin d} (w : Five L) (t : Index L z) (a : Gold L k (z i))
    (p : Walk L (z i) x) : chosen L z i x := by
  have s := (step_gold a).1
  have e := same_block w (t.expensive i) a
  have u := fixed_outside s p
  refine ⟨fun j b => u.1 j (by rw [←e];exact b),?_⟩
  have f : ∃ l, serves L l x := by
    cases p with
    | here => exact ⟨k,s⟩
    | step _ b v => exact ⟨_,keep b v⟩
  obtain ⟨l,b⟩ := f
  have m : HubBox.g L (z i) l = 1 := by
    rw [e];exact ite_eq_left (same_component (u.2 _ b).symm)
  refine ⟨l,?_,b.1⟩
  by_cases g : Gold L l (z i)
  · exact g
  simp [HubBox.g,g] at m

theorem chosen_clear (h : Double L) (w : Five L) (t : Index L z)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, sources L z i x)
    (cash : ∀ i, 7*fund (sources L z i) (fun _ => 1) + fund (sources L z i) (peak L) ≤
      7*fund (chosen L z i) (residue L) + 18*fund (chosen L z i) (dark L)) :
    720*4^d + 16*census 1 1 (single L) + base L +
      360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  let r := menu L (fun _ => 0)
  have ok : Safe L r := menu_safe _ _ (fun _ => Nat.zero_le _)
  have s (y) : spend L r y = 0 := Nat.eq_zero_of_le_zero (menu_le _ _ _)
  have m (i) : fund (chosen L z i) (idle L r) = 1080 * fund (chosen L z i) (dark L) := by
    unfold fund;rw [←census_mul]
    apply congrArg (census 1 1);funext y
    by_cases a : chosen L z i y <;> simp [a,idle,s]
  have b := local_settle h w ok (chosen_sep w t) (separate t) covers (fun _ => 0)
    (by intro i;rw [m];have := cash i;omega)
  omega

theorem chosen24 (h : Double L) (w : Five L) (t : Index L z)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, sources L z i x)
    (cash : ∀ i, 24 ≤ fund (chosen L z i) (dark L)) :
    720*4^d + 16*census 1 1 (single L) + base L +
      360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  apply chosen_clear h w t covers
  intro i
  have l : fund (sources L z i) (peak L) ≤ fund (sources L z i) (fun _ => 1) := by
    apply census_mono;intro x
    by_cases p : sources L z i x
    · simp only [p,ite_true,peak];split <;> omega
    simp [p]
  have := source54 h w t i;have := cash i;omega

end Ternary.Vault
