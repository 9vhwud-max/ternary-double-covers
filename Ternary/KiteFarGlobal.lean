import Ternary.KiteFarRow

/-! Average the two orientations to pay differently supported pairs. -/
namespace Ternary.KiteFar
open Lower Chart SupportCode Beacon IrisDist JadeDist
open Active.Refine.Foot.Offset.Carrier (dist)
open scoped Classical
set_option maxHeartbeats 2800000
variable {d : Nat} {b c : Box d} {L : List (Box d)}

theorem reverseMultiplier (h : support b ≠ support c) :
    3 ≤ multiplier b c + multiplier c b := by
  induction d with
  | zero => exact False.elim (h rfl)
  | succ d ih =>
    by_cases q : support b.2 = support c.2
    · have k (s t : Side) (n : pairBit s ≠ pairBit t) : 3 ≤ expand s t + expand t s := by
        cases s <;> cases t <;> simp [pairBit,expand] at *
      have v := k _ _ (fun z => h (supp.mpr ⟨z,q⟩))
      rw [multiplier,multiplier]
      exact Nat.le_trans v (Nat.add_le_add (Nat.le_mul_of_pos_right _ (positive _ _))
        (Nat.le_mul_of_pos_right _ (positive _ _)))
    have u (s t : Side) : 1 ≤ expand s t := by cases s <;> cases t <;> simp [expand]
    rw [multiplier,multiplier]
    exact Nat.le_trans (ih q) (Nat.add_le_add (Nat.le_mul_of_pos_left _ (u _ _))
      (Nat.le_mul_of_pos_left _ (u _ _)))

def invoice (g : Box d → Mask d → Nat) (b c : Box d) :=
  multiplier b c * jointSize b c * g b (profile b c)

def band (r : Nat) (b c : Box d) :=
  if 2 ≤ dist b c ∧ dist b c < r then jointSize b c else 0

def bandMass (L : List (Box d)) (r : Nat) :=
  total L (fun b => total L (band r b))

private theorem rev {r : Nat} (b c : Box d) : band r b c = band r c b := by
  have k : dist b c = dist c b := by
    unfold dist; apply congrArg sumI;funext i;simp only [eq_comm]
  have m : jointSize b c = jointSize c b := by
    unfold jointSize; apply congrArg (census 1 1);funext x;exact Nat.mul_comm _ _
  rw [band,band,k,m]

private theorem pairPay (g : Box d → Mask d → Nat) (r : Nat) (b c : Box d)
    (u : 0 < band r b c → g b (profile b c) = 1)
    (v : 0 < band r c b → g c (profile c b) = 1) :
    3*band r b c ≤ invoice g b c + invoice g c b + same (g b) b c := by
  by_cases p : 0 < band r b c
  · rw [invoice,invoice,u p,v (by rw [rev];exact p),Nat.mul_one,Nat.mul_one]
    have m : jointSize c b = jointSize b c := by
      unfold jointSize; apply congrArg (census 1 1);funext x;exact Nat.mul_comm _ _
    rw [m,same,u p,Nat.mul_one]
    unfold band at p ⊢
    split
    · next e =>
      have n : b ≠ c := by intro z;subst c;rw [self] at e;omega
      split
      · have := Nat.le_mul_of_pos_left (jointSize b c) (positive b c)
        have := Nat.le_mul_of_pos_left (jointSize b c) (positive c b)
        omega
      · next w =>
        have a := Nat.mul_le_mul_right (jointSize b c) (reverseMultiplier (b:=b) (c:=c)
          (fun eq => w ⟨n,eq⟩))
        rw [Nat.add_mul] at a;omega
    omega
  omega

private theorem swap (L R : List (Box d)) (f : Box d → Box d → Nat) :
    total L (fun b => total R (fun c => f c b)) = total R (fun c => total L (f c)) := by
  induction L with
  | nil => simp [total_const]
  | cons b L ih => simp only [total_cons,total_plus,ih]

theorem global (p : Safe L) (r : Nat) (g : Box d → Mask d → Nat)
    (u : ∀ b ∈ L, ∀ c ∈ L, 0 < band r b c → g b (profile b c) = 1) :
    12*bandMass L r ≤ 11*(2^d*priceSum L g) := by
  have z := total_le L _ _ (fun b i => total_le L _ _
    (fun c j => pairPay g r b c (u b i c j) (u c j b i)))
  simp only [total_plus,total_scale,swap L L (invoice g)] at z
  have a : total L (fun b => total L (invoice g b)) ≤ 2^d*priceSum L g := by
    rw [priceSum,←total_scale]
    apply total_le;intro b _
    have := distribution (packed p.nodup p.contact) b (g b)
    rw [Nat.one_mul] at this;exact this
  have v := total_le L _ _ (fun b _ => sameRow p b (g b))
  simp only [total_scale] at v
  unfold bandMass priceSum at *
  omega

noncomputable def buy (L : List (Box d)) (r : Nat) (b : Box d) (w : Mask d) :=
  if ∃ c ∈ L, 0 < band r b c ∧ profile b c = w then 1 else 0

noncomputable def countSets (L : List (Box d)) (r : Nat) := priceSum L (buy L r)

theorem shells (p : Safe L) (r : Nat) :
    12*bandMass L r ≤ 11*(2^d*countSets L r) := by
  apply global p r
  intro b _ c j h
  exact ite_eq_left ⟨c,j,h,rfl⟩

theorem farUpper (p : Safe L) (r : Nat) :
    12*far L ≤ 11*(2^d*countSets L r) + 12*(rate d r*L.length^2) := by
  have f (b c : Box d) : atFar b c ≤ band r b c + rate d r := by
    by_cases v : r ≤ dist b c
    · have t := separated b c v
      have := distBound b c
      rw [rate,ite_eq_right (show ¬d < r by omega),atFar];split <;> omega
    unfold atFar band;split <;> split <;> omega
  have t := total_le L _ _ (fun b _ => total_le L _ _ (fun c _ => f b c))
  simp only [total_plus,total_const] at t
  have z := shells p r
  rw [Nat.pow_two,←Nat.mul_assoc (rate d r)]
  unfold far bandMass at *
  omega

theorem allSets (p : Safe L) :
    12*far L ≤ 11*(2^d*countSets L (d+1)) := by
  simpa [rate] using farUpper p (d+1)

end Ternary.KiteFar
