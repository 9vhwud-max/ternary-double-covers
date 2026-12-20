import Ternary.CarrierSupport

/-! Count a physical pair once across all adjusted-deficit islands,
including different lifts and even different components. -/
namespace Ternary.Active.Refine.Foot.Offset.Carrier
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}
  {K : Window d → Nat}

variable {b c : Box d}

def dist (b c : Box d) := sumI (fun i => if axis b i = axis c i then 0 else 1)

private def common (s t : Side) :=
  sum4 (fun u => (overlap u s%2) * (overlap u t%2))

private theorem common_width (s t : Side) :
    common s t ≤ if s=t then 2 else 1 := by
  cases s with
  | one a | omitOne a =>
    cases t with
    | one b | omitOne b => revert a b; decide

private theorem factor_hit (b : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b = (overlap u b.1%2) * oddHit x b.2 := by
  change overlap u b.1 * vol x b.2 % 2 = _
  rw [Nat.mul_mod]
  unfold oddHit
  have z : overlap u b.1%2=0 ∨ overlap u b.1%2=1 := by omega
  rcases z with e|e <;> simp [e]

private theorem factor_both (b c : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b * oddHit (d:=d+1) (u,x) c =
      ((overlap u b.1%2)*(overlap u c.1%2)) * (oddHit x b.2*oddHit x c.2) := by
  rw [factor_hit,factor_hit c]
  ac_rfl

private theorem volume (b c : Box d) :
    dist b c ≤ d ∧ census 1 1 (fun x => oddHit x b * oddHit x c) ≤ 2^(d-dist b c) := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨lo,up⟩ := ih b.2 c.2
    have e : dist b c = (if b.1=c.1 then 0 else 1) + dist b.2 c.2 := rfl
    have prod : census 1 1 (fun x => oddHit x b * oddHit x c) =
        common b.1 c.1 * census 1 1 (fun x => oddHit x b.2 * oddHit x c.2) := by
      rw [census,←census_mul]
      apply congrArg (census 1 1)
      funext x
      simp only [factor_both,common,sum4,sum3,Nat.one_mul,Nat.add_mul]
    have f := Nat.mul_le_mul (common_width b.1 c.1) up
    rw [e,prod]
    by_cases same : b.1=c.1
    · rw [ite_eq_left same,Nat.zero_add]
      rw [ite_eq_left same] at f
      refine ⟨by omega,?_⟩
      rw [show d+1-dist b.2 c.2=d-dist b.2 c.2+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2]
      exact f
    rw [ite_eq_right same]
    rw [ite_eq_right same,Nat.one_mul] at f
    rw [show d+1-(1+dist b.2 c.2)=d-dist b.2 c.2 by omega]
    exact ⟨by omega,f⟩



def top (k : Nat) := if k = 4 then 40 else if 5 ≤ k then 80 else 0

def reduced (k : Nat) := if k = 4 then 20 else if 5 ≤ k then 24 else 0

noncomputable def quote (L : List (Box d)) (p : Box d × Box d) :=
  if Fan L p.1 p.2 4 then top (dist p.1 p.2) else reduced (dist p.1 p.2)

noncomputable def price (L : List (Box d)) (p : Box d × Box d) :=
  quote L p * 2^(d-dist p.1 p.2)

private theorem monotone (L : List (Box d)) (b c : Box d) {r s : Nat}
    (h : r ≤ s) (v : Fan L b c s) : Fan L b c r := by
  obtain ⟨x,i,q,m,e⟩ := v
  exact ⟨x,i,q,m,Nat.le_trans h e⟩

theorem rated (cov : Double L) (w : Five L) (h : load L x ≠ 0)
    (q : atPoint L x = [b,c]) :
    Fan L b c 3 ∧ load L x ≤ quote L (b,c) := by
  have r := fan cov w h q
  obtain ⟨_,t,s,a,g⟩ := size_spec w h
  have z : crowd L x ≤ dist b c := by
    apply sumI_mono; intro i
    by_cases v : serves L i x
    · simp [vote,v,split cov q v]
    simp [vote,v]
  refine ⟨monotone L b c s r,?_⟩
  have u := cap w x
  simp only [quote,top,reduced]
  by_cases e : Fan L b c 4
  · rw [ite_eq_left e]
    repeat' first | omega | split
  rw [ite_eq_right e]
  have low : stars L x < 4 := Nat.lt_of_not_le (fun n => e (monotone L b c n r))
  have y := bill_size w x
  rcases (show crowd L x = 4 ∨ crowd L x = 5 by omega) with m|m <;>
    rw [(size_spec w h).1,m] at y <;> simp at y <;> repeat' first | omega | split

theorem quote_cap (L : List (Box d)) (p : Box d × Box d) :
    32*price L p ≤ 80*2^d ∧ (¬Fan L p.1 p.2 4 → 32*price L p ≤ 40*2^d) := by
  let k := dist p.1 p.2
  have e : k ≤ d := (volume p.1 p.2).1
  have u : 2^k * 2^(d-k) = 2^d := by rw [←Nat.pow_add,Nat.add_sub_of_le e]
  have g : 32*quote L p ≤ 80*2^k ∧ (¬Fan L p.1 p.2 4 → 32*quote L p ≤ 40*2^k) := by
    change 32*(if Fan L p.1 p.2 4 then top k else reduced k) ≤ _ ∧
      (¬Fan L p.1 p.2 4 → 32*(if Fan L p.1 p.2 4 then top k else reduced k) ≤ _)
    by_cases a : k = 4
    · by_cases v : Fan L p.1 p.2 4 <;> simp [top,reduced,a,v]
    by_cases b : 5 ≤ k
    · have v : 32 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) b
      simp only [top,reduced,ite_eq_right a,ite_eq_left b]
      by_cases c : Fan L p.1 p.2 4 <;> simp [c] <;> omega
    simp [top,reduced,a,b]
  have mul (n) (h : 32*quote L p ≤ n * 2^k) : 32*price L p ≤ n * 2^d := by
    have t := Nat.mul_le_mul_right (2^(d-k)) h
    rw [Nat.mul_assoc,Nat.mul_assoc n,u] at t
    exact t
  exact ⟨mul 80 g.1,fun b => mul 40 (g.2 b)⟩

def Covers (L : List (Box d)) (C : List (Box d × Box d)) :=
  ∀ x b c, atRisk L x = 1 → load L x ≠ 0 → atPoint L x = [b,c] → (b,c) ∈ C

theorem full (cov : Double L) (w : Five L) (C : List (Box d × Box d))
    (h : ∀ b c, Fan L b c 3 → (b,c) ∈ C) : Covers L C :=
  fun _ b c _ e q => h b c (rated cov w e q).1

theorem catalogue (cov : Double L) (w : Five L) (C : List (Box d × Box d))
    (h : Covers L C) :
    1080*4^d + 104*census 1 1 (single L) + 9*residual L ≤
      1080*(2^d*L.length) + 9*total C (price L) := by
  let score (x : Window d) (p : Box d × Box d) :=
    quote L p * (oddHit x p.1 * oddHit x p.2)
  have row (x) : atRisk L x * load L x ≤ total C (score x) := by
    by_cases m : atRisk L x = 0
    · simp [m]
    by_cases e : load L x = 0
    · simp [e]
    have one : atRisk L x = 1 := by have := atRisk_bin L x; omega
    obtain ⟨b,c,q⟩ := two (size_spec w e).1
    have a := h x b c one e q
    have z : score x (b,c) = quote L (b,c) := by
      have u : b ∈ atPoint L x := by simp [q]
      have v : c ∈ atPoint L x := by simp [q]
      simp [score,(marked.mp u).2,(marked.mp v).2]
    obtain ⟨l,t,eq⟩ := List.append_of_mem a
    rw [one,Nat.one_mul,eq]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons,z]
    have := (rated cov w e q).2; omega
  have g := census_mono 1 1 row
  have exch (S : List (Box d × Box d)) :
      census 1 1 (fun x => total S (score x)) =
        total S (fun p => census 1 1 (fun x => score x p)) := by
    induction S with
    | nil => simp [census_const]
    | cons p T ih => simp only [total_cons,census_add,ih]
  rw [exch] at g
  have u : subtotal (atRisk L) (load L) ≤ total C (price L) := by
    apply Nat.le_trans g
    apply total_le; intro p _
    unfold score price
    rw [census_mul]
    exact Nat.mul_le_mul_left _ (volume p.1 p.2).2
  have := settlement cov w; omega

theorem scarcity (cov : Double L) (w : Five L) (C : List (Box d × Box d))
    (h : Covers L C) :
    48 * 2^d < 48 * L.length + C.length := by
  have b := total_le C _ _ (fun p _ => (quote_cap L p).1)
  rw [total_scale,total_const] at b
  have t := catalogue cov w C h
  have u := compulsory cov
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 48,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_add,Nat.mul_left_comm _ 48]
  rw [Nat.mul_assoc 80] at b
  omega

theorem few (cov : Double L) (w : Five L) (C : List (Box d × Box d))
    (h : Covers L C) (m : C.length ≤ 48) : 2^d ≤ L.length := by
  have := scarcity cov w C h; omega

end Ternary.Active.Refine.Foot.Offset.Carrier
