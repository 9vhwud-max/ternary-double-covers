import Ternary.RingBudget

/-! Cash value of the reverse-route bound. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}


noncomputable def residue (L : List (Box d)) (x : Window d) := surplusMark L x - 2

theorem point (h : Double L) (w : Five L) (x : Window d) :
    36 + 8*single L x + 28*free L x + 21*residue L x + 54*dark L x +
      12*Junction.high L x + Junction.spare L x +
      sumI (fun i => give L (Junction.net L) 3 (backing L) i x) ≤
    36*count L x + Junction.bill L x + 6*lateHole L x +
      sumI (fun i => Junction.demand L i x) := by
  by_cases m : 4 ≤ count L x
  case neg =>
    have := Junction.point h w x
    unfold residue dark; rw [ite_eq_right m]; omega
  have z : count L x ≠ 0 := by omega
  have e := out36 z
  rw [←Junction.audit] at e
  have := Junction.lower L x
  have a := Carrier.cap w x
  have b := cool h (by omega : 2 < count L x)
  have c := subset L x
  have r : rich L x = 0 := by omega
  have t :
      36 + 8*single L x + 28*free L x + 21*residue L x + 54*dark L x +
      (tariff (crowd L x) * crowd L x + step (crowd L x) * degree L x +
      rise (crowd L x) * rich L x + 3 * surplusMark L x * crowd L x) ≤ 36*count L x := by
    unfold residue dark free single surplusMark
    rw [b,r,ite_eq_left m]; have p : 0 < count L x := by omega
    rcases (show crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
        crowd L x = 4 ∨ crowd L x = 5 by omega) with q|q|q|q|q|q <;>
      rw [q] <;> simp [p,tariff] <;> omega
  unfold Junction.bill Junction.spare
  omega

theorem reserve (h : Double L) (w : Five L) :
    180*4^d + 4*census 1 1 (single L) + 140*census 1 1 (free L) +
      105*census 1 1 (residue L) + 270*census 1 1 (dark L) +
      60*census 1 1 (Junction.high L) + 5*census 1 1 (Junction.spare L) ≤
    180*(2^d*L.length) + 5*census 1 1 (Junction.bill L) := by
  have b := Junction.pooled h w (K:=fun _ => 1) (by intro x i s u; rfl)
  simp only [subtotal,Nat.one_mul] at b
  have a := census_mono 1 1 (point h w)
  simp only [census_add,census_mul,census_const,census_count,show 1+3*1=4 by rfl] at a
  have := second h w
  omega

/-- Available second directions. Distinct islands count the same
direction only once. -/
noncomputable def mask (L : List (Box d)) (i : Fin d) :=
  if ∃ x, 18 < Junction.bill L x ∧ Gold L i x then 1 else 0

private theorem ones (n : Nat) : sumI (fun _ : Fin n => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumI,ih,Nat.add_comm]

private theorem common (low : d ≤ 9) {y : Window d} (a : rich L x = 5)
    (b : rich L y = 5) : ∃ i, Gold L i x ∧ Gold L i y := by
  apply Classical.byContradiction;intro no
  have t (i) : HubBox.g L x i + HubBox.g L y i ≤ 1 := by
    unfold HubBox.g
    split <;> split <;> try omega
    exact False.elim (no ⟨i,by assumption,by assumption⟩)
  have := sumI_mono t
  rw [sumI_add,ones,show sumI (HubBox.g L x) = 5 from a,
    show sumI (HubBox.g L y) = 5 from b] at this
  omega

theorem mask_cap (w : Five L) (low : d ≤ 9) : sumI (mask L) ≤ 5 := by
  by_cases yes : ∃ x, 18 < Junction.bill L x
  case neg =>
    have no (i) : ¬∃ x, 18 < Junction.bill L x ∧ Gold L i x :=
      fun ⟨x,a,_⟩ => yes ⟨x,a⟩
    have z : mask L = fun _ => 0 := funext fun i => ite_eq_right (no i)
    rw [z,sumI_zero];omega
  obtain ⟨x,p⟩ := yes
  have n := (Junction.large_full p).1
  have le (j) : mask L j ≤ HubBox.g L x j := by
    unfold mask
    split
    · rename_i m
      obtain ⟨y,e,g⟩ := m
      obtain ⟨k,a,b⟩ := common low n (Junction.large_full e).1
      have z (i) : HubBox.g L x i ≤ component L k i := by
        by_cases v : Gold L i x
        · simp [HubBox.g,v,component,linked (step_gold a).1 (step_gold v).1]
        simp [HubBox.g,v]
      have eq := full_sum z (Nat.le_antisymm (sumI_mono z)
        (Nat.le_trans (w k) (Nat.le_of_eq n.symm))) j
      rw [eq]; simp [component,linked (step_gold b).1 (step_gold g).1]
    exact Nat.zero_le _
  exact Nat.le_trans (sumI_mono le) (Nat.le_of_eq n)

/-- Truncated net bill in twentieths. -/
noncomputable def levy (L : List (Box d)) (M : Fin d → Nat) (x : Window d) :=
  20 * Junction.bill L x - 9 * (wt L x * routes L M x)

theorem global (h : Double L) (w : Five L) {M : Fin d → Nat} (cap : sumI M ≤ 5) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (levy L M) := by
  have p (x : Window d) :
      20*Junction.bill L x ≤ levy L M x + 9*(wt L x * routes L M x) := by
    unfold levy;omega
  have a := census_mono 1 1 p
  rw [census_add,census_mul,census_mul] at a
  have q := Nat.mul_le_mul_right (census 1 1 (dark L)) (Nat.mul_le_mul_left 24 cap)
  have := capacity h w M
  have := reserve h w
  omega

theorem cleared (h : Double L) (w : Five L) {M : Fin d → Nat} (cap : sumI M ≤ 5)
    (cheap : census 1 1 (levy L M) ≤ 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L)) : 2^d < L.length := by
  have := global h w cap
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

noncomputable def bucket (L : List (Box d)) (lo hi : Nat) (x : Window d) :=
  if 18 < Junction.bill L x ∧ lo ≤ routes L (mask L) x ∧ routes L (mask L) x < hi
    then 1 else 0

theorem max_bill (L : List (Box d)) (x : Window d) : Junction.bill L x ≤ 24 := by
  unfold Junction.bill
  by_cases e : over L x = 0
  · omega
  have := (site e).2;omega

theorem rates (L : List (Box d)) (x : Window d) :
    levy L (mask L) x + 24*bucket L 4 16 x +
      360*(Junction.large L x - bucket L 0 16 x) ≤
    360*Junction.charged L x + 120*bucket L 0 2 x + 48*bucket L 2 4 x := by
  have := max_bill L x
  unfold levy wt bucket Junction.large Junction.charged
  by_cases a : 18 < Junction.bill L x
  case neg =>
    simp only [a,false_and,ite_false,Nat.zero_mul,show ¬21 < Junction.bill L x by omega]
    split <;> omega
  simp only [a,true_and,Nat.zero_le,ite_true,show Junction.bill L x ≠ 0 by omega,ite_false]
  split <;> (repeat' split) <;> omega

theorem nine {R : List (Box 9)} (h : Double R) (w : Five R) (m : R.length < 512) :
    15361 + 10*census 1 1 (Junction.high R) + census 1 1 (bucket R 4 16) +
      15*census 1 1 (fun x => Junction.large R x - bucket R 0 16 x) ≤
    15*census 1 1 (Junction.charged R) + 5*census 1 1 (bucket R 0 2) +
      2*census 1 1 (bucket R 2 4) := by
  have p := census_mono 1 1 (rates R)
  simp only [census_add,census_mul] at p
  have := global h w (mask_cap w (by decide))
  have := compulsory h
  omega

/-- Reprice a corner by its actual incoming traffic. This has no
restriction on dimension or on the number of five-axis components. -/
noncomputable def sharing (L : List (Box d)) (y : Window d) :=
  scan (mask L) (traffic L) y

noncomputable def rate (L : List (Box d)) (y : Window d) :=
  if 4 ≤ count L y then 1080 / max 1 (sharing L y) else 0

noncomputable def net (L : List (Box d)) (x : Window d) :=
  20 * Junction.bill L x - wt L x * paths L (mask L) (rate L) x

theorem rate_floor (m : 4 ≤ count L x) {k : Nat} (small : k ≤ 1080)
    (lightly : k * sharing L x ≤ 1080) : k ≤ rate L x := by
  unfold rate;rw [ite_eq_left m]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < max 1 (sharing L x))).mpr
  cases Nat.le_total 1 (sharing L x) with
  | inl p => rw [Nat.max_eq_right p];exact lightly
  | inr p => rw [Nat.max_eq_left p,Nat.mul_one];exact small

theorem sharing_cap (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (m : 4 ≤ count L x) : sharing L x ≤ 120 := by
  have t := Nat.mul_le_mul_left 24 cap
  apply Nat.le_trans _ t
  unfold sharing scan;rw [←sumI_mul]
  apply sumI_mono;intro i
  rw [Nat.mul_comm 24];exact Nat.mul_le_mul_left _ (row_cap h w m i)

theorem adaptive (h : Double L) (w : Five L) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (net L) := by
  have p (x : Window d) :
      20*Junction.bill L x ≤ net L x + wt L x * paths L (mask L) (rate L) x := by
    unfold net; omega
  have q (x : Window d) :
      rate L x * scan (mask L) (traffic L) x ≤ 1080 * dark L x := by
    change rate L x * sharing L x ≤ _
    unfold rate dark
    split
    · rw [Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right 1 (sharing L x)))
        (Nat.div_mul_le_self _ _)
    simp
  have a := census_mono 1 1 p
  rw [census_add,census_mul,reverse_paths] at a
  have b := census_mono 1 1 q
  rw [census_mul] at b
  have := reserve h w
  omega
end Ternary.Active.Refine.Foot.Offset.Front.Purse
