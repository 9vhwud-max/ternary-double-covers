import Ternary.Probe

/-! The two products need not be proportional. A four-entry Hölder
estimate combines them at every coordinate without introducing roots. -/
namespace Ternary.Projection
open Lower Chart
variable {d n : Nat}

theorem lift_holder {D : Nat} (hn : 1 ≤ n) (w x y : Window d → Nat)
    (he : ∀ v, D * w v ^ (n+1) ≤ x v ^ n * y v) :
    D * census 1 1 w ^ (n+1) ≤ census 1 1 x ^ n * census 1 1 y := by
  induction d with
  | zero => exact he ()
  | succ d ih =>
    rw [next,next x,next y]
    apply holder hn
    intro v
    exact ih _ _ _ (fun c => he (v,c))

structure Test (n : Nat) where
  fine : Kernel
  rough : Kernel
  W : Probe → Cut → Nat
  D : Probe → Nat
  M : Nat
  fine_sum : ∀ q s, four (fine q s) = M
  rough_sum : ∀ q s, four (rough q s) = M
  local_bound : ∀ q s t v, bit q s = bit q t → overlap v s = 1 →
    D q * W q v ^ (n+1) ≤ fine q s v ^ n * rough q t v

variable (T : Test n)
private theorem compose {a b i j x y u v : Nat}
    (h : a * i^(n+1) ≤ x^n*y) (g : b * j^(n+1) ≤ u^n*v) :
    a*b*(i*j)^(n+1) ≤ (x*u)^n*(y*v) := by
  rw [Nat.mul_pow,Nat.mul_pow]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul h g)
    (Nat.le_of_eq (by ac_rfl)))

private theorem base (p : Query d) (b r : Box d) (c : Window d)
    (hs : signature p b = signature p r) (hv : vol c b % 2 = 1) :
    factors T.D p * weight T.W p c ^ (n+1) ≤ core T.fine p b c ^ n * core T.rough p r c := by
  induction d with
  | zero => simp [factors,weight,core]
  | succ d ih =>
    have h₀ : bit p.1 b.1 = bit p.1 r.1 := congrArg Prod.fst hs
    have htail : signature p.2 b.2 = signature p.2 r.2 := congrArg Prod.snd hs
    rw [vol,Nat.mul_mod] at hv
    rcases overlap_cases c.1 b.1 with h|h|h
    · simp [h] at hv
    · simp [h] at hv
      exact compose (T.local_bound _ _ _ _ h₀ h) (ih p.2 b.2 r.2 c.2 htail hv)
    · simp [h] at hv

private theorem mono_cost {a u v x y : Nat} (h : a ≤ u^n*v) (hu : u ≤ x) (hv : v ≤ y) :
    a ≤ x^n*y := Nat.le_trans h (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) hv)

private theorem flip_overlap (v : Cut) (s : Side) (he : overlap v s = 2) :
    overlap v (flip s) = 1 := by
  cases v <;> cases s <;> revert he <;> decide +revert

theorem local_product (p : Query d) (b r : Box d) (c : Window d)
    (hs : signature p b = signature p r) (hv : vol c b % 4 ≠ 0) :
    factors T.D p * weight T.W p c ^ (n+1) ≤
      spread T.fine p b c ^ n * spread T.rough p r c := by
  induction d with
  | zero => simp [factors,weight,spread]
  | succ d ih =>
    have h₀ : bit p.1 b.1 = bit p.1 r.1 := congrArg Prod.fst hs
    have htail : signature p.2 b.2 = signature p.2 r.2 := congrArg Prod.snd hs
    rw [vol] at hv
    rw [factors,weight,spread,spread]
    rcases overlap_cases c.1 b.1 with h|h|h
    · simp [h] at hv
    · rw [h,Nat.one_mul] at hv
      exact mono_cost (compose (T.local_bound _ _ _ _ h₀ h) (ih p.2 b.2 r.2 c.2 htail hv))
        (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · rw [h] at hv
      have h₁ := flip_same _ _ _ h₀
      have h₂ := flip_overlap _ _ h
      have h₃ := base T p.2 b.2 r.2 c.2 htail (by omega)
      exact mono_cost (compose (T.local_bound _ _ _ _ h₁ h₂) h₃)
        (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem product_bound (hn : 1 ≤ n) {L R : List (Box d)} {p : Query d}
    (h : Double L) (hr : Represents p L R) :
    factors T.D p * factors (fun q => four (T.W q)) p ^ (n+1) ≤
      ((d+1)*T.M^d*L.length)^n * ((d+1)*T.M^d*R.length) := by
  rw [← census_weight, ← all_cost T.fine T.fine_sum p L, ← all_cost T.rough T.rough_sum p R]
  apply lift_holder hn
  intro c
  obtain ⟨b,hb,hv⟩ := witness h c
  obtain ⟨r,hr,he⟩ := hr b hb
  exact mono_cost (local_product T p b r c he hv) (member_cost (fun x => spread T.fine p x c) hb) (member_cost (fun x => spread T.rough p x c) hr)

end Ternary.Projection
