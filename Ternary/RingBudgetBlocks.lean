import Ternary.RingBudgetFarPay

/-! No global bound on the number of directions. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}


private theorem fixed_block (w : Five L) (e : 21 < Junction.bill L x) (g : Gold L i x) :
    HubBox.g L x = component L i := by
  have le (j) : HubBox.g L x j ≤ component L i j := by
    by_cases q : Gold L j x
    · simp [HubBox.g,q,component,linked (step_gold g).1 (step_gold q).1]
    simp [HubBox.g,q]
  have a : sumI (HubBox.g L x) = 5 :=
    (Junction.large_full (by omega : 18 < Junction.bill L x)).1
  exact funext (full_sum le (Nat.le_antisymm (sumI_mono le) (by have := w i;omega)))

private theorem split_blocks (h : Double L) (w : Five L) (y : Window d) (n : Nat)
    (P : Window d → Prop) [DecidablePred P] (M : Fin d → Nat)
    (size : sumI M = n) (sites : ∀ x, P x → 21 < Junction.bill L x ∧ Far L x y)
    (axes : ∀ x, P x → ∀ i, HubBox.g L x i ≤ M i) :
    census 1 1 (fun x => if P x then 1 else 0) ≤ 12 * (n / 5) := by
  induction n using Nat.strongRecOn generalizing P M with
  | ind n ih =>
    by_cases yes : ∃ u, P u
    case neg =>
      have z (x) : ¬P x := fun px => yes ⟨x,px⟩
      simp [z,census_const]
    obtain ⟨u,pu⟩ := yes
    have e := (sites u pu).1
    let K := HubBox.g L u
    let Q := fun x => P x ∧ HubBox.g L x = K
    let R := fun x => P x ∧ HubBox.g L x ≠ K
    have a : sumI K = 5 := (Junction.large_full (by omega : 18 < Junction.bill L u)).1
    have one : census 1 1 (fun x => if Q x then 1 else 0) ≤ 12 := by
      apply single_bound h w (Nat.le_of_eq a) y Q
      intro x q;obtain ⟨p,t⟩ := q
      refine ⟨(sites x p).1,(sites x p).2,?_⟩
      intro i;rw [←t]
      by_cases b : Gold L i x <;> simp [HubBox.g,b]
    let N := fun i => M i - K i
    have l : sumI N + 5 = n := by
      rw [←a,←sumI_add,←size]
      apply congrArg sumI;funext i;exact Nat.sub_add_cancel (axes _ pu i)
    have le (x) (p : R x) (i) : HubBox.g L x i ≤ N i := by
      by_cases g : Gold L i x
      · have v : ¬Gold L i u := fun t => p.2
          ((fixed_block w (sites _ p.1).1 g).trans (fixed_block w e t).symm)
        have := axes x p.1 i
        simpa [N,K,HubBox.g,v] using this
      simp [HubBox.g,g]
    have rest := ih (sumI N) (by omega) R N rfl (fun x p => sites x p.1) le
    have b (x) : (if P x then 1 else 0) ≤
        (if Q x then 1 else 0) + (if R x then 1 else 0) := by
      by_cases s : HubBox.g L x = K <;> simp [Q,R,s]
    have both := census_mono 1 1 b
    rw [census_add] at both
    omega

theorem far_any (h : Double L) (w : Five L) (y : Window d) :
    census 1 1 (winners L y) ≤ 12 * (sumI (mask L) / 5) := by
  apply split_blocks h w y _ (fun x => 21 < Junction.bill L x ∧ Far L x y)
    (mask L) rfl (fun _ p => p)
  intro x p i
  by_cases b : Gold L i x
  · have e : 18 < Junction.bill L x := by have := p.1;omega
    have t : mask L i = 1 := ite_eq_left ⟨x,e,b⟩
    simp [HubBox.g,b,t]
  simp [HubBox.g,b]

/-- Count directions separately for each target, not for each island. -/
noncomputable def localMask (L : List (Box d)) (y : Window d) (i : Fin d) :=
  if ∃ x, 21 < Junction.bill L x ∧ Far L x y ∧ Gold L i x then 1 else 0

noncomputable def users (L : List (Box d)) (y : Window d) := census 1 1 (winners L y)

theorem congestion (h : Double L) (w : Five L) (y : Window d) :
    users L y ≤ 12 * (sumI (localMask L y) / 5) := by
  apply split_blocks h w y _ (fun x => 21 < Junction.bill L x ∧ Far L x y)
    (localMask L y) rfl (fun _ p => p)
  intro x p i
  by_cases b : Gold L i x
  · have t : localMask L y i = 1 := ite_eq_left ⟨x,p.1,p.2,b⟩
    simp [HubBox.g,b,t]
  simp [HubBox.g,b]

noncomputable def ticket (L : List (Box d)) (y : Window d) :=
  1080 / max 1 (users L y) * dark L y

noncomputable def earnings (L : List (Box d)) (x : Window d) :=
  census 1 1 (fun y => ticket L y * winners L y x)

noncomputable def adjusted (L : List (Box d)) (x : Window d) :=
  20 * Junction.bill L x - earnings L x

theorem ticket_min {y : Window d} (v : 4 ≤ count L y) {k : Nat} (r : k ≤ 1080)
    (s : k * users L y ≤ 1080) : k ≤ ticket L y := by
  unfold ticket dark
  rw [ite_eq_left v,Nat.mul_one]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < max 1 (users L y))).mpr
  cases Nat.le_total 1 (users L y) with
  | inl p => rw [Nat.max_eq_right p];exact s
  | inr p => rw [Nat.max_eq_left p,Nat.mul_one];exact r

theorem all_blocks (h : Double L) (w : Five L) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (adjusted L) := by
  have q (y : Window d) : census 1 1 (fun x => ticket L y * winners L y x) ≤
      1080*dark L y := by
    rw [census_mul]
    change ticket L y * users L y ≤ _
    unfold ticket
    rw [Nat.mul_right_comm]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right 1 (users L y)))
        (Nat.div_mul_le_self _ _)
  have b : census 1 1 (earnings L) ≤ 1080*census 1 1 (dark L) := by
    unfold earnings;rw [flip_sum,←census_mul]; exact census_mono _ _ q
  have p (x : Window d) : 20*Junction.bill L x ≤ adjusted L x + earnings L x := by
    unfold adjusted;omega
  have a := census_mono 1 1 p
  rw [census_mul,census_add] at a
  have := reserve h w
  omega

theorem joint_two (e : 21 < Junction.bill L x) {y z : Window d} (n : y ≠ z)
    (a : Far L x y) (b : Far L x z) :
    adjusted L x ≤ 480 - (ticket L y + ticket L z) := by
  have t (q : Window d) :
      ticket L y * (if q=y then 1 else 0) + ticket L z * (if q=z then 1 else 0) ≤
        ticket L q * winners L q x := by
    by_cases hy : q=y
    · subst q; simp [n,winners,e,a]
    by_cases hz : q=z
    · subst q; simp [hy,winners,e,b]
    simp [hy,hz]
  have u := census_mono 1 1 t
  rw [census_add,census_mul,census_mul] at u
  have l : ticket L y + ticket L z ≤ earnings L x :=
    Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_right _ (delta y))
      (Nat.le_mul_of_pos_right _ (delta z))) u
  have := max_bill L x
  unfold adjusted;omega

theorem sparse_pair (e : 21 < Junction.bill L x) {y z : Window d} (n : y ≠ z)
    (a : Far L x y) (m : 4 ≤ count L y) (b : Far L x z) (r : 4 ≤ count L z) :
    (users L y ≤ 18 → users L z ≤ 18 → adjusted L x ≤ 360) ∧
    (users L y ≤ 12 → users L z ≤ 12 → adjusted L x ≤ 300) ∧
    (users L y ≤ 4 → users L z ≤ 4 → adjusted L x = 0) := by
  have := joint_two e n a b
  refine ⟨?_,?_,?_⟩
  · intro u v
    have := ticket_min (k:=60) m (by decide) (by omega)
    have := ticket_min (k:=60) r (by decide) (by omega);omega
  · intro u v
    have := ticket_min (k:=90) m (by decide) (by omega)
    have := ticket_min (k:=90) r (by decide) (by omega);omega
  intro u v
  have := ticket_min (k:=270) m (by decide) (by omega)
  have := ticket_min (k:=270) r (by decide) (by omega);omega

/-- Arbitrary simultaneous rates at both distances, in twentieths.
The single target budget is checked before summing across all islands. -/
theorem combined (h : Double L) (w : Five L) (a b : Window d → Nat)
    (cost : ∀ y, a y * sharing L y + b y * users L y ≤ 1080 * dark L y) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (fun x => 20*Junction.bill L x -
      (wt L x * paths L (mask L) a x + census 1 1 (fun y => b y * winners L y x))) := by
  let r (x : Window d) := wt L x * paths L (mask L) a x +
    census 1 1 (fun y => b y * winners L y x)
  have z : census 1 1 r ≤ 1080 * census 1 1 (dark L) := by
    have q := census_mono 1 1 cost
    rw [census_add,census_mul] at q
    unfold r
    rw [census_add,reverse_paths,flip_sum]
    simp only [census_mul]
    exact q
  have p (x) : 20*Junction.bill L x ≤ (20*Junction.bill L x - r x) + r x := by omega
  have j := census_mono 1 1 p
  rw [census_mul,census_add] at j
  have := reserve h w
  change _ ≤ 720*(2^d*L.length) + census 1 1 (fun x => 20*Junction.bill L x - r x)
  omega

theorem coexist (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*census 1 1 (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) ≤
    720*(2^d*L.length) + census 1 1 (fun x => 20*Junction.bill L x -
      (3 * (wt L x * routes L (mask L) x) + 60*distance L x)) := by
  have p (y) : 3 * dark L y * sharing L y + 60 * dark L y * users L y ≤
      1080 * dark L y := by
    by_cases m : 4 ≤ count L y
    · have := sharing_cap h w cap m
      have u : users L y ≤ 12 := far_bound h w cap y
      simp only [dark,m,ite_true,Nat.mul_one];omega
    simp [dark,m]
  have t := combined h w (fun y => 3*dark L y) (fun y => 60*dark L y) p
  have lin (i : Fin d) (x) (f : Window d → Nat) :
      allAt i (fun t => 3 * f t) x = 3 * allAt i f x := by
    simp only [allAt,sum4,sum3,Nat.mul_add]
  have sc (x) : scan (mask L) (fun y => 3 * dark L y) x = 3 * scan (mask L) (dark L) x := by
    simp only [scan,row,Nat.mul_left_comm _ 3,lin,sumI_mul]
  have e (x) : paths L (mask L) (fun y => 3*dark L y) x = 3*routes L (mask L) x := by
    unfold routes paths
    rw [←sumI_mul];apply congrArg sumI;funext i
    by_cases v : Gold L i x <;> simp only [v,ite_true,ite_false,sc,Nat.mul_left_comm _ 3,
      lin,Nat.mul_zero]
  simp only [e,Nat.mul_left_comm _ 3,Nat.mul_assoc 60,census_mul] at t
  exact t

theorem joint_rate (L : List (Box d)) (x : Window d)
    (s : 3 * (wt L x * routes L (mask L) x) + 60*distance L x ≥ 120) :
    20*Junction.bill L x - (3 * (wt L x * routes L (mask L) x) +
      60*distance L x) ≤ 360 := by
  have := max_bill L x;omega

theorem mixed_hits (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y)
    (k : 2 * D.length + 5 * distance L x ≥ 10) :
    20*Junction.bill L x - (3 * (wt L x * routes L (mask L) x) +
      60*distance L x) ≤ 360 := by
  apply joint_rate
  have := count_routes h w (by omega : 18 < Junction.bill L x) nd z
  unfold wt;rw [ite_eq_left e];omega
end Ternary.Active.Refine.Foot.Offset.Front.Purse
