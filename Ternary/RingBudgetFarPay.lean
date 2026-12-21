import Ternary.RingBudgetFar

/-! Global five-change rebates. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}


theorem flip_sum {n : Nat} (f : Window d → Window n → Nat) :
    census 1 1 (fun x => census 1 1 (f x)) =
      census 1 1 (fun y => census 1 1 (fun x => f x y)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [census]
    simp only [Nat.one_mul,←census_add]
    rw [ih];apply congrArg (census 1 1);funext y;rw [census];simp only [Nat.one_mul]

private theorem entry (f : Window d → Nat) (x : Window d) :
    f x ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    rw [census]
    apply Nat.le_trans _ (ih _ x)
    simp only [Nat.one_mul]
    have cs : ∀ a : Cut, a = none ∨ a = some 0 ∨ a = some 1 ∨ a = some 2 := by
      intro a; cases a with
      | none => exact .inl rfl
      | some v => simp; omega
    rcases cs u with rfl|rfl|rfl|rfl <;> omega

theorem delta (x : Window d) :
    1 ≤ census 1 1 (fun y => if y=x then 1 else 0) :=
  Nat.le_trans (by simp) (entry _ x)

noncomputable def distance (L : List (Box d)) (x : Window d) :=
  census 1 1 (fun y => dark L y * winners L y x)

theorem two_hits (e : 21 < Junction.bill L x) (p : PaidFar L x) : 2 ≤ distance L x := by
  obtain ⟨y,z,n,a,b,c,r⟩ := p
  have t (q : Window d) :
      (if q=y then 1 else 0) + (if q=z then 1 else 0) ≤ dark L q * winners L q x := by
    by_cases hy : q=y
    · subst q; simp [n,dark,winners,e,b,a]
    by_cases hz : q=z
    · subst q; simp [hy,dark,winners,e,r,c]
    simp [hy,hz]
  have u := census_mono 1 1 t
  rw [census_add] at u
  exact Nat.le_trans (Nat.add_le_add (delta y) (delta z)) u

theorem far_capacity (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5) :
    census 1 1 (distance L) ≤ 12 * census 1 1 (dark L) := by
  unfold distance
  rw [flip_sum,←census_mul]
  apply census_mono;intro y
  rw [census_mul,Nat.mul_comm 12]
  exact Nat.mul_le_mul_left _ (far_bound h w cap y)

/-- Half-unit tariff after paying for every heavy far corner. -/
noncomputable def farNet (L : List (Box d)) (x : Window d) :=
  2 * Junction.bill L x - 9 * distance L x

theorem far_bills (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5) :
    360*4^d + 8*census 1 1 (single L) + 280*census 1 1 (free L) +
      210*census 1 1 (residue L) + 120*census 1 1 (Junction.high L) +
      10*census 1 1 (Junction.spare L) ≤
    360*(2^d*L.length) + 5*census 1 1 (farNet L) := by
  have p (x : Window d) :
      2*Junction.bill L x ≤ farNet L x + 9*distance L x := by
    unfold farNet;omega
  have a := census_mono 1 1 p
  rw [census_add,census_mul,census_mul] at a
  have := far_capacity h w cap
  have := reserve h w
  omega

theorem peak_cost (e : 21 < Junction.bill L x) (p : PaidFar L x) :
    farNet L x ≤ 30 ∧ (6 ≤ distance L x → farNet L x = 0) := by
  have := two_hits e p
  have := max_bill L x
  unfold farNet;omega

noncomputable def peak (L : List (Box d)) (x : Window d) :=
  if 21 < Junction.bill L x then 1 else 0

noncomputable def covered (L : List (Box d)) (x : Window d) :=
  if 21 < Junction.bill L x ∧ PaidFar L x then 1 else 0

theorem far_nine {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    6145 + 4*census 1 1 (Junction.high R) + 3*census 1 1 (covered R) ≤
    6*census 1 1 (Junction.charged R) + census 1 1 (Junction.large R) +
      census 1 1 (peak R) := by
  have p (x : Window 9) : farNet R x + 18*covered R x ≤
      36*Junction.charged R x + 6*Junction.large R x + 6*peak R x := by
    have t := max_bill R x
    unfold covered Junction.charged Junction.large peak
    split
    · rename_i a
      have := (peak_cost a.1 a.2).1
      have := a.1
      (repeat' split) <;> omega
    unfold farNet
    (repeat' split) <;> omega
  have a := census_mono 1 1 p
  simp only [census_add,census_mul] at a
  have := far_bills h w (mask_cap w (by decide))
  have := compulsory h
  omega

theorem far_cleared (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (cheap : census 1 1 (farNet L) ≤ 56*census 1 1 (free L) +
      42*census 1 1 (residue L) + 24*census 1 1 (Junction.high L) +
      2*census 1 1 (Junction.spare L)) : 2^d < L.length := by
  have := far_bills h w cap
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega
end Ternary.Active.Refine.Foot.Offset.Front.Purse
