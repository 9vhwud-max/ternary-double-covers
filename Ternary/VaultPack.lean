import Ternary.FoldPool

/-! Density of expensive centres on one ordinary five-axis fibre. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}

private noncomputable def emit (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Gold L i x ∧ 18 < Junction.bill L x then 1 else 0

private theorem emit_le (h : Double L) (w : Five L) (x : Window d) (i : Fin d) :
    allAt i (emit L i) x ≤ vote L x i := by
  by_cases yes : ∃ v, Gold L i (put x i v) ∧ 18 < Junction.bill L (put x i v)
  case neg =>
    have z (v) : emit L i (put x i v) = 0 := ite_eq_right (fun a => yes ⟨v,a⟩)
    simp [allAt,sum4,sum3,z]
  obtain ⟨v,a,e⟩ := yes
  let y := put x i v
  change 18 < Junction.bill L y at e
  have t := five w (Junction.large_full e).1
  obtain ⟨b,c,p⟩ := HubBox.centre h (Junction.branches (by omega : Junction.bill L y ≠ 0)).1
  have s := step_gold a
  obtain ⟨pb,pc,ne⟩ := p.sides h s
  have ord (f : Window d → Nat) : allAt i f x =
      f (put y i none) + f y + f (flip b y i) + f (flip c y i) := by
    have l := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i)
      (fun z => f (put y i z))
    rw [put_back] at l
    rw [show allAt i f x = allAt i f y by simp only [y,allAt,put_twice]]
    exact l
  have z (r : Window d) (q : count L r = 0 ∨ crowd L r < 5) : emit L i r = 0 := by
    apply ite_eq_right;intro g
    have := five w (Junction.large_full g.2).1
    have := (Junction.branches (by omega : Junction.bill L r ≠ 0)).1.1
    omega
  have tv : vote L x i = 1 := by
    have ax := (gold_fixed L i x v).mp a
    simp [vote,(step_gold ax).1]
  rw [ord,tv,z _ (.inl s.2),
    z _ (.inr (Nat.lt_succ_of_le (HubBox.profile h p a t).2.2)),
    z _ (.inr (Nat.lt_succ_of_le (HubBox.profile h p.swap a t).2.2))]
  unfold emit;split <;> omega

private theorem arms (h : Double L) (w : Five L)
    (g : Fin d → Nat) (s : Fin d → Cut) (inside : SpanT.area g s x)
    (e : 18 < Junction.bill L x) (a : Gold L i x) (v : g i = 1)
    (f : Nat → Nat) (B : Nat) (lo : ∀ j k : Nat, j+k=6 → B ≤ f j + f k) :
    B ≤ allAt i (fun y => if SpanT.area g s y then arm L y * f (crowd L y) else 0) x := by
  have t := five w (Junction.large_full e).1
  obtain ⟨b,c,p⟩ := HubBox.centre h (Junction.branches (by omega : Junction.bill L x ≠ 0)).1
  have good (b c : Box d) (p : Centre L x b c) :
      SpanT.area g s (flip b x i) ∧ arm L (flip b x i) = 1 := by
    constructor
    · intro k
      by_cases r : i=k
      · subst k
        have u := inside i
        simp [v] at u
        simp [Chart.flip,v,axis_put_self]
        generalize axis b i = q
        generalize axis x i = m at *
        cases q <;> cases m <;> simp_all only [switch,not_true_eq_false,reduceCtorEq,not_false_eq_true]
      unfold Chart.flip
      rw [axis_put_other _ _ _ _ r]; exact inside k
    have pos : count L (flip b x i) ≠ 0 := by
      have m := Free.Cross.move p.2.1 i
      rw [←Carrier.point_size];intro z
      rw [List.length_eq_zero_iff.mp z] at m;contradiction
    have q := positive h ((fixed L i x _).mpr a.1.1) pos
    exact ite_eq_left ⟨q,Nat.lt_succ_of_le (HubBox.profile h p a t).2.2⟩
  obtain ⟨pb,pc,ne⟩ := p.sides h (step_gold a)
  have ord (f : Window d → Nat) : allAt i f x =
      f (put x i none) + f x + f (flip b x i) + f (flip c x i) := by
    have l := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i)
      (fun z => f (put x i z))
    rw [put_back] at l;exact l
  obtain ⟨ab,ub⟩ := good b c p
  obtain ⟨ac,uc⟩ := good c b p.swap
  rw [ord]
  simp only [ab,ac,ub,uc,ite_true,Nat.one_mul]
  have := lo _ _ (HubBox.profile h p a t).1
  omega

private theorem packing (w : Five L)
    (Q : Window d → Prop) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) (exp : ∀ x, Q x → 18 < Junction.bill L x)
    (B C : Nat) (c : Fin d → Window d → Nat) (r : Window d → Nat)
    (cap : ∀ y, r y * sumI (fun i => allAt i (c i) y) ≤ C * arm L y)
    (out : ∀ x, Q x → ∀ i, Gold L i x →
      B ≤ c i x * allAt i (fun y => if SpanT.area g s y then r y else 0) x) :
    (B * 5 + C) * fund Q (fun _ => 1) ≤ C * 243 := by
  let f := fun y => if SpanT.area g s y then r y else 0
  have a : B * 5 * fund Q (fun _ => 1) ≤
      census 1 1 (fun x => sumI (fun i => c i x * allAt i f x)) := by
    unfold fund;rw [←census_mul]
    apply census_mono;intro x
    by_cases q : Q x
    · simp only [q,ite_true,Nat.mul_one]
      have t : sumI (HubBox.g L x) = 5 := (Junction.large_full (exp x q)).1
      rw [←t,←sumI_mul]
      apply sumI_mono;intro i
      unfold HubBox.g; split
      · rw [Nat.mul_one];exact out _ q _ (by assumption)
      simp
    simp [q]
  have eq : census 1 1 (fun x => sumI (fun i => c i x * allAt i f x)) =
      census 1 1 (fun x => f x * sumI (fun i => allAt i (c i) x)) := by
    simp only [←sumI_mul,census_sumI]
    apply congrArg sumI; funext i; exact sum_rows i (c i) f
  rw [eq] at a
  rw [Nat.add_mul]
  have vol : census 1 1 (SpanT.grid g s) = 243 := by
    rw [SpanT.volume g s bits,size]
  rw [←vol]
  refine Nat.le_trans (Nat.add_le_add a (Nat.le_refl _)) ?_
  unfold fund;rw [←census_mul,←census_add,←census_mul]
  apply census_mono;intro x
  by_cases q : Q x
  · have t := five w (Junction.large_full (exp x q)).1
    have no : arm L x = 0 := by simp [arm,t]
    have z := cap x
    simp [no] at z
    simp [f,q,inside _ q,SpanT.grid,z]
  by_cases e : SpanT.area g s x
  · have z := cap x
    have u : arm L x ≤ 1 := by unfold arm;split <;> omega
    have l := Nat.mul_le_mul_left C u
    simp [f,q,e,SpanT.grid];omega
  simp [f,q,e,SpanT.grid]

theorem vault_pack (h : Double L) (w : Five L)
    (Q : Window d → Prop) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) (exp : ∀ x, Q x → 18 < Junction.bill L x)
    (meet : ∀ x, Q x → ∀ i, Gold L i x → g i = 1) :
    fund Q (fun _ => 1) ≤ 56 := by
  let r := fun y => arm L y * (6 - crowd L y)
  have cap (y) : r y * sumI (fun i => allAt i (emit L i) y) ≤ 9 * arm L y := by
    have z : sumI (fun i => allAt i (emit L i) y) ≤ crowd L y := sumI_mono (emit_le h w y)
    have q : ∀ n : Nat, (6 - n) * n ≤ 9 := by
      intro n
      by_cases m : n < 6
      · rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with
          rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [Nat.sub_eq_zero_of_le (by omega : 6 ≤ n)];simp
    apply Nat.le_trans (Nat.mul_le_mul_left (r y) z)
    unfold r;rw [Nat.mul_assoc,Nat.mul_comm 9];exact Nat.mul_le_mul_left _ (q _)
  have v := packing w Q g s bits size inside exp 6 9 (emit L) r cap
  suffices (6*5+9)*fund Q (fun _ => 1) ≤ 9*243 by omega
  apply v;intro x q i a
  simp only [emit,a,exp x q,and_self,ite_true,Nat.one_mul]
  exact arms h w g s (inside x q) (exp x q) a (meet x q i a)
    (fun n => 6 - n) 6 (by intros;omega)

theorem vault_regular (h : Double L) (w : Five L)
    (Q : Window d → Prop) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) (reg : ∀ x, Q x → RegularPeak L x)
    (meet : ∀ x, Q x → ∀ i, Gold L i x → g i = 1) :
    fund Q (fun _ => 1) ≤ 40 := by
  have exp (x) (q : Q x) : 18 < Junction.bill L x := by have := reg_high (reg x q);omega
  have cap (y) : arm L y * sumI (fun i => allAt i (origin L i) y) ≤ 2 * arm L y := by
    by_cases a : arm L y = 0
    · simp [a]
    have b : arm L y = 1 := by unfold arm at *;split at a <;> simp_all
    rw [b,Nat.mul_one,←b];exact cap_arm w y
  have v := packing w Q g s bits size inside exp 2 2 (origin L) (arm L) cap
  suffices (2*5+2)*fund Q (fun _ => 1) ≤ 2*243 by omega
  apply v;intro x q i a
  simp only [origin,a,reg x q,and_self,ite_true,Nat.one_mul]
  simpa only [Nat.mul_one] using arms h w g s (inside x q) (exp x q) a (meet x q i a)
    (fun _ => 1) 2 (by intros;decide)

theorem vault_fibre (cap : sumI (mask L) ≤ 5)
    (P : Window d → Prop) (s : Fin d → Cut)
    (same : ∀ x, P x → ∀ i, mask L i = 0 → axis x i = s i) (ex : ∃ x, ExpPart L P x) :
    sumI (mask L) = 5 ∧ ∀ x, ExpPart L P x → SpanT.area (mask L) s x := by
  obtain ⟨x,_,e⟩ := ex
  have f : HubBox.g L x = mask L := by
    funext i
    by_cases b : Gold L i x
    · simp [HubBox.g,b,(gold_mask cap e i).mp b]
    have n : mask L i ≠ 1 := mt (gold_mask cap e i).mpr b
    have l : mask L i ≤ 1 := by unfold mask;split <;> omega
    simp [HubBox.g,b,show mask L i=0 by omega]
  constructor
  · rw [←f];exact (Junction.large_full e).1
  intro y a i
  split
  · exact same y a.1 i (by assumption)
  rename_i n
  have l : mask L i ≤ 1 := by unfold mask;split <;> omega
  have b : Gold L i y := (gold_mask cap a.2 i).mpr (by omega)
  intro z
  have m := (step_gold b).2
  rw [←z,put_back] at m
  have u := a.2
  have := (Junction.branches (by omega : Junction.bill L y ≠ 0)).1.1
  omega

theorem vault_high (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P : Window d → Prop) (s : Fin d → Cut)
    (same : ∀ x, P x → ∀ i, mask L i = 0 → axis x i = s i) :
    fund (ExpPart L P) (fun _ => 1) ≤ 56 := by
  by_cases ex : ∃ x, ExpPart L P x
  case neg =>
    have z (x) : ¬ ExpPart L P x := fun q => ex ⟨x,q⟩
    simp [fund,z,census_const]
  obtain ⟨size,inside⟩ := vault_fibre cap P s same ex
  have bits (i) : mask L i ≤ 1 := by unfold mask;split <;> omega
  exact vault_pack h w _ (mask L) s bits size inside (fun _ q => q.2)
    (fun _ q i => (gold_mask cap q.2 i).mp)

theorem vault_reg40 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P : Window d → Prop) (s : Fin d → Cut)
    (same : ∀ x, P x → ∀ i, mask L i = 0 → axis x i = s i)
    (reg : ∀ x, ExpPart L P x → RegularPeak L x) :
    fund (ExpPart L P) (fun _ => 1) ≤ 40 := by
  by_cases ex : ∃ x, ExpPart L P x
  case neg =>
    have z (x) : ¬ ExpPart L P x := fun q => ex ⟨x,q⟩
    simp [fund,z,census_const]
  obtain ⟨size,inside⟩ := vault_fibre cap P s same ex
  have bits (i) : mask L i ≤ 1 := by unfold mask;split <;> omega
  exact vault_regular h w _ (mask L) s bits size inside reg
    (fun _ q i => (gold_mask cap q.2 i).mp)

/-- An arbitrary component, with no bound on the total number of active axes. -/
theorem vault_block (h : Double L) (w : Five L) (i : Fin d) (s : Fin d → Cut)
    (Q : Window d → Prop) (exp : ∀ x, Q x → 18 < Junction.bill L x)
    (act : ∀ x, Q x → Gold L i x)
    (same : ∀ x, Q x → ∀ j, component L i j = 0 → axis x j = s j) :
    fund Q (fun _ => 1) ≤ 56 := by
  by_cases ex : ∃ x, Q x
  case neg =>
    have z (x) : ¬ Q x := fun q => ex ⟨x,q⟩
    simp [fund,z,census_const]
  obtain ⟨u,q⟩ := ex
  have le (x) (r : Q x) (j) : HubBox.g L x j ≤ component L i j := by
    by_cases a : Gold L j x
    · simp [HubBox.g,a,component,linked (step_gold (act x r)).1 (step_gold a).1]
    simp [HubBox.g,a]
  have bits (j) : component L i j ≤ 1 := by unfold component;split <;> omega
  have eq (x) (r : Q x) : HubBox.g L x = component L i := by
    have a : sumI (HubBox.g L x) = 5 := (Junction.large_full (exp x r)).1
    exact funext (full_sum (le x r) (Nat.le_antisymm (sumI_mono (le x r)) (by have := w i;omega)))
  have size : sumI (component L i) = 5 := by rw [←eq _ q];exact (Junction.large_full (exp u q)).1
  refine vault_pack h w Q (component L i) s bits size ?_ exp ?_
  · intro x r j
    split
    · exact same x r j (by assumption)
    rename_i n
    rw [←eq _ r] at n
    have b : Gold L j x := by unfold HubBox.g at n;split at n <;> grind
    intro z
    have m := (step_gold b).2
    rw [←z,put_back] at m
    have a := exp x r
    have := (Junction.branches (by omega : Junction.bill L x ≠ 0)).1.1
    omega
  intro x r j a;rw [←eq _ r];simp [HubBox.g,a]

theorem vault_payment (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P R : Window d → Prop) (s : Fin d → Cut)
    (same : ∀ x, P x → ∀ i, mask L i = 0 → axis x i = s i)
    (mass : 64 ≤ fund R (residue L) ∨
      (46 ≤ fund R (residue L) ∧ ∀ x, ExpPart L P x → RegularPeak L x)) :
    unpaid L R (ExpPart L P) = 0 ∧
      ((∀ x, ExpPart L P x → RegularPeak L x) → 120 ≤ spareCash L R (ExpPart L P)) := by
  have a := fund_cap L (ExpPart L P)
  have b := vault_high h w cap P s same
  unfold unpaid spareCash
  constructor
  · rcases mass with m | ⟨m,r⟩
    · omega
    have c := vault_reg40 h w cap P s same r
    omega
  intro r
  have c := vault_reg40 h w cap P s same r
  rcases mass with m | ⟨m,_⟩ <;> omega

theorem vault_line (h : Double L) (w : Five L)
    (Q : Window d → Prop) (exp : ∀ x, Q x → 18 < Junction.bill L x)
    (act : ∀ x, Q x → Gold L i x) (y : Window d) :
    allAt i (fun x => if Q x then 1 else 0) y ≤ vote L y i := by
  have le (v) : (if Q (put y i v) then 1 else 0) ≤ emit L i (put y i v) := by
    split
    · rename_i q;simp [emit,act _ q,exp _ q]
    exact Nat.zero_le _
  refine Nat.le_trans ?_ (emit_le h w y i)
  exact Nat.add_le_add (le none)
    (Nat.add_le_add (Nat.add_le_add (le (some 0)) (le (some 1))) (le (some 2)))

end Ternary.Active.Refine.Foot.Offset.Front.Purse
