import Ternary.FoldPayRate
import Ternary.SpanTightGrid

/-! Disjoint pools of excess mass can clear unrelated source fibres.
The two families must be separately disjoint, but they need not coincide. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


variable {n : Nat}

noncomputable def fund (P : Window d → Prop) (f : Window d → Nat) :=
  census 1 1 (fun x => if P x then f x else 0)

theorem fund_eq (P : Window d → Prop) [DecidablePred P] (f : Window d → Nat) :
    fund P f = census 1 1 (fun x => if P x then f x else 0) := by
  unfold fund
  apply congrArg (census 1 1);funext x
  by_cases p : P x <;> simp [p]

theorem fund_cap (L : List (Box d)) (Q : Window d → Prop) :
    fund Q (tariff2345 L 1 30 12 36) ≤ 480 * fund Q (fun _ => 1) := by
  unfold fund;rw [←census_mul]
  apply census_mono;intro x
  have := max_bill L x
  change (if Q x then tariff2345 L 1 30 12 36 x else 0) ≤ 480 * (if Q x then 1 else 0)
  unfold tariff2345;split <;> omega

theorem pool278 (L : List (Box d)) (P Q : Window d → Prop)
    (mass : 278 ≤ fund P (residue L)) (small : fund Q (fun _ => 1) ≤ 243) :
    fund Q (tariff2345 L 1 30 12 36) ≤ 420 * fund P (residue L) := by
  have := fund_cap L Q;omega

theorem pool292 (L : List (Box d)) (P Q : Window d → Prop)
    (mass : 292 ≤ fund P (residue L)) (small : fund Q (fun _ => 1) ≤ 243) :
    fund Q (tariff2345 L 1 30 12 36) + 6000 ≤ 420 * fund P (residue L) := by
  have := fund_cap L Q;omega

theorem ordinary_cap (Q : Window d → Prop)
    (g : Fin d → Nat) (s : Fin d → Cut) (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) :
    fund Q (fun _ => 1) ≤ 243 := by
  refine Nat.le_trans (show fund Q (fun _ => 1) ≤ census 1 1 (SpanT.grid g s) from ?_) ?_
  · apply census_mono;intro x
    by_cases q : Q x
    · simp [q,SpanT.grid,inside _ q]
    simp [q]
  rw [SpanT.volume g s bits,size];decide

theorem pool_ordinary (L : List (Box d)) (P Q : Window d → Prop)
    (mass : 278 ≤ fund P (residue L))
    (g : Fin d → Nat) (s : Fin d → Cut) (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) :
    fund Q (tariff2345 L 1 30 12 36) ≤ 420 * fund P (residue L) :=
  pool278 L P Q mass (ordinary_cap Q g s bits size inside)

theorem pool_one (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P Q : Window d → Prop) (credit : Nat)
    (clears : fund Q (tariff2345 L 1 30 12 36) + credit ≤ 420 * fund P (residue L)) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*fund (fun x => ¬ P x) (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) + credit ≤
    720*(2^d*L.length) + fund (fun x => ¬ Q x) (tariff2345 L 1 30 12 36) := by
  have cut (A : Window d → Prop) (f : Window d → Nat) :
      fund A f + fund (fun x => ¬ A x) f = census 1 1 f := by
    unfold fund;rw [←census_add]
    apply congrArg (census 1 1);funext x;by_cases a : A x <;> simp [a]
  have a := fold_rates h w cap
  have := cut P (residue L)
  have := cut Q (tariff2345 L 1 30 12 36)
  omega

def Separate (P : Fin n → Window d → Prop) := ∀ i j x, P i x → P j x → i=j

def offPool (P : Fin n → Window d → Prop) (x : Window d) := ¬∃ i, P i x

theorem funds (P : Fin n → Window d → Prop) (s : Separate P) (f : Window d → Nat) :
    sumI (fun i => fund (P i) f) + fund (offPool P) f = census 1 1 f := by
  unfold fund
  rw [←census_sumI,←census_add]
  apply congrArg (census 1 1);funext x
  by_cases h : ∃ i, P i x
  · obtain ⟨i,p⟩ := h
    have no : ¬offPool P x := fun q => q ⟨i,p⟩
    have t (j) : (if P j x then f x else 0) = f x * (if j=i then 1 else 0) := by
      by_cases e : j=i
      · simp [e,p]
      have u : ¬ P j x := fun q => e (s j i x q p)
      simp [u,e]
    simp only [ite_eq_right no,Nat.add_zero,t,sumI_mul,sumI_delta,Nat.mul_one]
  have z (i) : ¬ P i x := fun q => h ⟨i,q⟩
  simp [z,show offPool P x from h,sumI_zero]

noncomputable def unpaid (L : List (Box d)) (P Q : Window d → Prop) :=
  fund Q (tariff2345 L 1 30 12 36) - 420 * fund P (residue L)

noncomputable def spareCash (L : List (Box d)) (P Q : Window d → Prop) :=
  420 * fund P (residue L) - fund Q (tariff2345 L 1 30 12 36)

theorem pooled (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P Q : Fin n → Window d → Prop) (sp : Separate P) (sq : Separate Q) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*fund (offPool P) (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) + sumI (fun i => spareCash L (P i) (Q i)) ≤
    720*(2^d*L.length) + fund (offPool Q) (tariff2345 L 1 30 12 36) +
      sumI (fun i => unpaid L (P i) (Q i)) := by
  have r := fold_rates h w cap
  have p := funds P sp (residue L)
  have q := funds Q sq (tariff2345 L 1 30 12 36)
  have eq (i) : fund (Q i) (tariff2345 L 1 30 12 36) + spareCash L (P i) (Q i) =
      420 * fund (P i) (residue L) + unpaid L (P i) (Q i) := by
    unfold unpaid spareCash;omega
  have e := congrArg sumI (funext eq)
  rw [sumI_add,sumI_add,sumI_mul] at e;omega

theorem pool_strict (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P Q : Fin n → Window d → Prop) (sp : Separate P) (sq : Separate Q)
    (cheap : fund (offPool Q) (tariff2345 L 1 30 12 36) +
      sumI (fun i => unpaid L (P i) (Q i)) ≤
      560*census 1 1 (free L) + 420*fund (offPool P) (residue L) +
      240*census 1 1 (Junction.high L) + 20*census 1 1 (Junction.spare L) +
      sumI (fun i => spareCash L (P i) (Q i))) : 2^d < L.length := by
  have := pooled h w cap P Q sp sq
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem pool_void (L : List (Box d)) (P Q : Window d → Prop)
    (mass : 278 ≤ fund P (residue L)) (small : fund Q (fun _ => 1) ≤ 243) :
    unpaid L P Q = 0 ∧ 120 ≤ spareCash L P Q := by
  have := fund_cap L Q
  unfold unpaid spareCash;omega

theorem pool_clear (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P Q : Fin n → Window d → Prop) (sp : Separate P) (sq : Separate Q)
    (mass : ∀ i, 278 ≤ fund (P i) (residue L))
    (small : ∀ i, fund (Q i) (fun _ => 1) ≤ 243)
    (cheap : fund (offPool Q) (tariff2345 L 1 30 12 36) ≤
      560*census 1 1 (free L) + 420*fund (offPool P) (residue L) +
      240*census 1 1 (Junction.high L) + 20*census 1 1 (Junction.spare L) +
      120*n) : 2^d < L.length := by
  apply pool_strict h w cap P Q sp sq
  have a (i) := pool_void L (P i) (Q i) (mass i) (small i)
  have z (i) : unpaid L (P i) (Q i) = 0 := (a i).1
  have t := sumI_mono (fun i => (a i).2)
  have k : ∀ r : Nat, sumI (fun _ : Fin r => 120) = 120*r := by
    intro r;induction r with
    | zero => rfl
    | succ r ih => rw [sumI,ih];omega
  rw [k] at t
  rw [funext z,sumI_zero];omega


def ExpPart (L : List (Box d)) (P : Window d → Prop) (x : Window d) :=
  P x ∧ 18 < Junction.bill L x

theorem pool_high (cap : sumI (mask L) ≤ 5) (P : Window d → Prop)
    (s : Fin d → Cut) (same : ∀ x, P x → ∀ i, mask L i = 0 → axis x i = s i) :
    fund (ExpPart L P) (fun _ => 1) ≤ 243 := by
  by_cases ex : ∃ x, ExpPart L P x
  case neg =>
    have z (x) : ¬ ExpPart L P x := fun q => ex ⟨x,q⟩
    simp [fund,z,census_const]
  obtain ⟨x,_,e⟩ := ex
  have f : HubBox.g L x = mask L := by
    funext i
    by_cases b : Gold L i x
    · simp [HubBox.g,b,(gold_mask cap e i).mp b]
    have n : mask L i ≠ 1 := mt (gold_mask cap e i).mpr b
    have l : mask L i ≤ 1 := by unfold mask;split <;> omega
    simp [HubBox.g,b,show mask L i=0 by omega]
  have size : sumI (mask L) = 5 := by rw [←f]; exact (Junction.large_full e).1
  have bits (i) : mask L i ≤ 1 := by unfold mask;split <;> omega
  apply ordinary_cap _ (mask L) s bits size
  intro y a i
  split
  · exact same y a.1 i (by assumption)
  rename_i n
  have b : Gold L i y := (gold_mask cap a.2 i).mpr (by have := bits i;omega)
  intro z
  have m := (step_gold b).2
  rw [←z,put_back] at m
  have u := a.2
  have := (Junction.branches (by omega : Junction.bill L y ≠ 0)).1.1
  omega

theorem remove_high (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P : Fin n → Window d → Prop) (sp : Separate P)
    (s : Fin n → Fin d → Cut)
    (same : ∀ j x, P j x → ∀ i, mask L i = 0 → axis x i = s j i)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ j, P j x)
    (mass : ∀ j, 278 ≤ fund (P j) (residue L)) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*fund (offPool P) (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) + 120*n + 360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  let Q := fun i => ExpPart L (P i)
  have sq : Separate Q := fun i j x a b => sp i j x a.1 b.1
  have u := pooled h w cap P Q sp sq
  have a (j) := pool_void L (P j) (Q j) (mass j) (pool_high cap (P j) (s j) (same j))
  have z (j) : unpaid L (P j) (Q j) = 0 := (a j).1
  have t := sumI_mono (fun j => (a j).2)
  have k : ∀ r : Nat, sumI (fun _ : Fin r => 120) = 120*r := by
    intro r;induction r with
    | zero => rfl
    | succ r ih => rw [sumI,ih];omega
  rw [k] at t;rw [funext z,sumI_zero] at u
  have line (x) : (if offPool Q x then tariff2345 L 1 30 12 36 x else 0) +
      360*Junction.large L x ≤ 360*Junction.charged L x := by
    by_cases e : 18 < Junction.bill L x
    · obtain ⟨j,p⟩ := covers x e
      have no : ¬ offPool Q x := fun a => a ⟨j,p,e⟩
      simp [no,Junction.large,Junction.charged,e,show Junction.bill L x ≠ 0 by omega]
    simp only [Junction.large,Junction.charged,tariff2345]
    (repeat' split) <;> omega
  have l := census_mono 1 1 line
  rw [census_add,census_mul,census_mul] at l
  unfold fund at u ⊢;omega


end Ternary.Active.Refine.Foot.Offset.Front.Purse
