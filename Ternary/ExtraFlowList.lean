import Ternary.ExtraFlowRate

/-! Charge a list of physical pairs only once, even when both kinds
of crossing occur and the pair supports many disjoint islands. -/
namespace Ternary.Active.Refine.Cascade.Flow.Extra
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}


open SupportCode Foot Foot.Offset
variable {M : Fin d → Window d → Nat}

private def common (s t : Side) :=
  sum4 (fun u => (Ternary.Lower.overlap u s%2) * (Ternary.Lower.overlap u t%2))

private theorem common_width (s t : Side) :
    common s t ≤ if s=t then 2 else 1 := by
  cases s with
  | one a | omitOne a =>
    cases t with
    | one b | omitOne b => revert a b; decide

private theorem factor_hit (b : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b = (Ternary.Lower.overlap u b.1%2) * oddHit x b.2 := by
  change Ternary.Lower.overlap u b.1 * vol x b.2 % 2 = _
  rw [Nat.mul_mod]
  unfold oddHit
  have z : Ternary.Lower.overlap u b.1%2=0 ∨ Ternary.Lower.overlap u b.1%2=1 := by omega
  rcases z with e|e <;> simp [e]

private theorem factor_both (b c : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b * oddHit (d:=d+1) (u,x) c =
      ((Ternary.Lower.overlap u b.1%2)*(Ternary.Lower.overlap u c.1%2)) * (oddHit x b.2*oddHit x c.2) := by
  rw [factor_hit,factor_hit c]
  ac_rfl

private theorem volume (b c : Box d) :
    Carrier.dist b c ≤ d ∧ census 1 1 (fun x => oddHit x b * oddHit x c) ≤ 2^(d-Carrier.dist b c) := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨lo,up⟩ := ih b.2 c.2
    have e : Carrier.dist b c = (if b.1=c.1 then 0 else 1) + Carrier.dist b.2 c.2 := rfl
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
      rw [show d+1-Carrier.dist b.2 c.2=d-Carrier.dist b.2 c.2+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2]
      exact f
    rw [ite_eq_right same]
    rw [ite_eq_right same,Nat.one_mul] at f
    rw [show d+1-(1+Carrier.dist b.2 c.2)=d-Carrier.dist b.2 c.2 by omega]
    exact ⟨by omega,f⟩
def quote (p : Box d × Box d) := rate p.1 p.2 * 2^(d-Carrier.dist p.1 p.2)

theorem ceiling (p : Box d × Box d) : 4 * quote p ≤ 2^d := by
  let k := Carrier.dist p.1 p.2
  have low : k ≤ d := (volume p.1 p.2).1
  have eq : 2^k * 2^(d-k) = 2^d := by rw [←Nat.pow_add,Nat.add_sub_of_le low]
  have t : 4 * min 2 (k-1) ≤ 2^k := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ 3 ≤ k by omega) with z|z|z|z
    · rw [z]; decide
    · rw [z]; decide
    · rw [z]; decide
    have h : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) z
    omega
  have h := Nat.mul_le_mul_right (2^(d-k)) t
  rw [eq,Nat.mul_assoc] at h
  exact h

variable {J : List (Box d × Box d)}

def Covers (L : List (Box d)) (A C : Fin d → Prop) (r : Fin d → Nat)
    (J : List (Box d × Box d)) :=
  ∀ x b c, Incident L A C r x → Carrier.atPoint L x = [b,c] → (b,c) ∈ J

theorem list_bound (cov : Double L) (five : size A = 5) (safe : Safe L A C r)
    (inj : Distinct r) (p : Pick L A M (occupied L)) (catalogue : Covers L A C r J) :
    census 1 1 (unpaid L A C r M) ≤ 4550 * total J quote := by
  let score (x : Window d) (p : Box d × Box d) :=
    4550 * (rate p.1 p.2 * (oddHit x p.1 * oddHit x p.2))
  have row (x) : unpaid L A C r M x ≤ total J (score x) := by
    by_cases m : unpaid L A C r M x = 0
    · simp [m]
    obtain ⟨e,b,c,q,h⟩ := billed cov five safe inj p m
    have a := catalogue x b c e q
    have z : score x (b,c) = 4550 * rate b c := by
      have u : b ∈ Carrier.atPoint L x := by simp [q]
      have v : c ∈ Carrier.atPoint L x := by simp [q]
      simp [score,(Carrier.marked.mp u).2,(Carrier.marked.mp v).2]
    obtain ⟨l,t,eq⟩ := List.append_of_mem a
    rw [eq]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons,z]
    omega
  have g := census_mono 1 1 row
  have exch (S : List (Box d × Box d)) :
      census 1 1 (fun x => total S (score x)) =
        total S (fun p => census 1 1 (fun x => score x p)) := by
    induction S with
    | nil => simp [census_const]
    | cons p T ih => simp only [total_cons,census_add,ih]
  rw [exch] at g
  rw [← total_scale]
  apply Nat.le_trans g
  apply total_le; intro p _
  unfold score quote
  rw [census_mul,census_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (volume p.1 p.2).2)

theorem ledger (cov : Double L) (five : size A = 5) (n : Two L A C)
    (safe : Safe L A C r) (inj : Distinct r)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (catalogue : Covers L A C r J) :
    547641 * 4^d ≤ 546816 * (2^d * L.length) + 582400 * total J quote := by
  obtain ⟨M,p⟩ := pick_guard (universal cov tied)
  have t := Flow.joint cov five n p r
  have s := list_bound cov five safe inj p catalogue
  have row (x) : scar L A C r M x + 2 * (w (h A x) * toll L A C r x) ≤
      unpaid L A C r M x + spare L A C r M x := by
    unfold unpaid; omega
  have b := census_mono 1 1 row
  rw [census_add,census_mul,census_add] at b
  simp only [pool,subtotal] at t
  omega

theorem scarcity (cov : Double L) (five : size A = 5) (n : Two L A C)
    (safe : Safe L A C r) (inj : Distinct r)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (catalogue : Covers L A C r J) :
    547641 * 2^d ≤ 546816 * L.length + 145600 * J.length := by
  have t := ledger cov five n safe inj tied catalogue
  have bound := total_le J _ _ (fun p _ => ceiling p)
  rw [total_scale,total_const] at bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm _ 547641,Nat.mul_left_comm _ 546816,
    Nat.mul_left_comm _ 145600,←Nat.mul_pow,show 2*2=4 by decide]
  omega

theorem compensate (cov : Double L) (five : size A = 5) (n : Two L A C)
    (safe : Safe L A C r) (inj : Distinct r)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (catalogue : Covers L A C r J) (U : Window d → Nat) (bin : ∀ x, U x ≤ 1)
    (loss : subtotal U (count L) ≤ subtotal U (fun _ => 1)) :
    546816 * (subtotal U (fun _ => 1) - subtotal U (count L)) + 825 * 4^d ≤
      546816 * (subtotal (outside U) (count L) - subtotal (outside U) (fun _ => 1)) +
      582400 * total J quote := by
  have t := ledger cov five n safe inj tied catalogue
  have m := partition bin (count L)
  rw [census_count] at m
  have a := partition bin (fun _ => 1)
  rw [census_const,Nat.one_mul] at a
  change _ = 4^d at a
  omega

theorem few (cov : Double L) (five : size A = 5) (n : Two L A C)
    (safe : Safe L A C r) (inj : Distinct r)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (catalogue : Covers L A C r J) (small : 145600 * J.length < 825 * 2^d + 546816) :
    2^d ≤ L.length := by
  have t := scarcity cov five n safe inj tied catalogue
  omega

end Ternary.Active.Refine.Cascade.Flow.Extra
