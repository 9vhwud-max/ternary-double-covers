import Ternary.AdaptTickets
import Ternary.IslandDelete

/-! Return the *actual* surplus of each retained productive line to its
three positive windows. The resulting local crossing price counts each
unit once, including at multiple crossings. -/
namespace Ternary.Active.Refine.Cascade.Crossing
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d}
  {K : Window d → Nat} {a x : Window d}

def Narrow (L : List (Box d)) (A : Fin d → Prop) :=
  ∀ i, A i → sumI (band L A i) ≤ 4

noncomputable def fee (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  occupied L x * (4 * (6 - degree L A x))

noncomputable def tip (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  owner L A i x * (allAt i (fee L A) x - 36 / degree L A x)

noncomputable def returned (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  sumI (fun k => occupied L x * allAt k (tip L A k) x)

noncomputable def unspent (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  108 * (count L x - 1) - 3 * (fee L A x * degree L A x)

noncomputable def price (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  unspent L A x + returned L A x

private theorem cap (w : Narrow L A) (x : Window d) : degree L A x ≤ 4 := by
  by_cases z : degree L A x = 0
  · omega
  obtain ⟨i,p⟩ := some_live z
  exact Nat.le_trans (bounds p).2 (w i p.1.1)

private theorem three (cov : Double L) (p : Live L A i x) :
    allAt i (occupied L) x = 3 := by
  have h := only_one cov p
  have e (u) : owner L A i (put x i u) + occupied L (put x i u) = 1 := by
    simp [owner,bit,moved p,emptyAt,occupied]; split <;> simp
  have := e none; have := e (some 0); have := e (some 1); have := e (some 2)
  simp only [allAt,sum4,sum3] at h ⊢
  omega

theorem tip_floor (cov : Double L) (w : Narrow L A) (p : Live L A i x)
    (z : count L x = 0) :
    4 * (10 - degree L A x) ≤ allAt i (fee L A) x := by
  have r := Outer.pressure p z
  have := w i p.1.1
  obtain ⟨b,c,v,_,_,h⟩ := arrange (fun u => degree L A (put x i u)) (axis x i)
  have e := three cov p
  rw [allAt,← h,put_back] at r e ⊢
  have o : occupied L x = 0 := by simp [occupied,z]
  have m (u) : occupied L (put x i u) ≤ 1 := by unfold occupied; split <;> omega
  have := m b; have := m c; have := m v
  unfold fee
  rw [o,show occupied L (put x i b) = 1 by omega,show occupied L (put x i c) = 1 by omega,
    show occupied L (put x i v) = 1 by omega]
  have := cap w x
  omega

private theorem pay (cov : Double L) (w : Narrow L A) (i : Fin d) (x : Window d) :
    tip L A i x + (36 / degree L A x) * owner L A i x =
      owner L A i x * allAt i (fee L A) x := by
  by_cases p : Live L A i x
  · by_cases z : count L x = 0
    · have h := tip_floor cov w p z
      have := (bounds p).1; have := cap w x
      simp [tip,owner,emptyAt,z,bit,p]
      rcases (show degree L A x = 1 ∨ degree L A x = 2 ∨ degree L A x = 3 ∨
        degree L A x = 4 by omega) with e|e|e|e <;> rw [e] at h ⊢ <;> omega
    simp [tip,owner,emptyAt,z]
  simp [tip,owner,bit,p]

private theorem remit_tip (cov : Double L) (w : Narrow L A) (st : Stable L A K) (i : Fin d) :
    subtotal K (tip L A i) + subtotal K (fun x => (36 / degree L A x) * owner L A i x) =
      subtotal K (fun x => fee L A x * bit L A x i) := by
  let g x := K x * fee L A x
  have a (x) : K x * tip L A i x + K x * (36 / degree L A x * owner L A i x) =
      owner L A i x * allAt i g x := by
    rw [←Nat.mul_add,pay cov w]
    by_cases p : Live L A i x
    · simp only [g,allAt,sum4,sum3,st i x p,Nat.mul_add]
      ac_rfl
    simp [owner,bit,p]
  have b (x) : g x * allAt i (owner L A i) x = K x * (fee L A x * bit L A x i) := by
    by_cases p : Live L A i x
    · simp [only_one cov p,g,bit,p]
    have no (u : Cut) : ¬ Live L A i (put x i u) := by
      intro v
      have t := moved v (axis x i)
      rw [put_twice,put_back] at t
      exact p t
    simp [allAt,sum4,sum3,owner,bit,p,no]
  unfold subtotal
  rw [← census_add,funext a,line_swap,funext b]

private theorem rebate (cov : Double L) (st : Stable L A K) (i : Fin d) :
    subtotal K (fun x => occupied L x * allAt i (tip L A i) x) =
      3 * subtotal K (tip L A i) := by
  let g x := K x * occupied L x
  have a (x) : tip L A i x * allAt i g x = 3 * (K x * tip L A i x) := by
    by_cases p : Live L A i x
    · have h : allAt i g x = K x * allAt i (occupied L) x := by
        simp only [g,allAt,sum4,sum3,st i x p,Nat.mul_add]
      rw [h,three cov p]; ac_rfl
    simp [tip,owner,bit,p]
  unfold subtotal
  simp only [←Nat.mul_assoc]
  rw [line_swap,funext a,census_mul]


noncomputable def bare (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  if degree L A x = 0 then emptyAt L x else 0

private theorem local_tab (cov : Double L) (w : Narrow L A) (x : Window d) :
    108 + unspent L A x + 3 * sumI (fun i => fee L A x * bit L A x i) =
      108 * count L x + 108 * bare L A x +
        3 * sumI (fun i => 36 / degree L A x * owner L A i x) := by
  unfold owner
  rw [sumI_mul,sumI_mul,sumI_mul]
  change 108 + unspent L A x + 3 * (fee L A x * degree L A x) =
    108 * count L x + 108 * bare L A x +
      3 * (36 / degree L A x * (emptyAt L x * degree L A x))
  have k : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  have := cap w x
  rcases (show degree L A x = 0 ∨ degree L A x = 1 ∨ degree L A x = 2 ∨
      degree L A x = 3 ∨ degree L A x = 4 by omega) with e|e|e|e|e <;>
    by_cases z : count L x = 0 <;>
    simp [bare,emptyAt,unspent,fee,occupied,e,z] <;> omega

private theorem sum_dirs (f : Fin d → Window d → Nat) :
    subtotal K (fun x => sumI (fun i => f i x)) = sumI (fun i => subtotal K (f i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i c => K c * f i c)

private theorem plus (f g : Window d → Nat) :
    subtotal K (fun c => f c + g c) = subtotal K f + subtotal K g := by
  simp only [subtotal,Nat.mul_add,census_add]

private theorem times (a : Nat) (f : Window d → Nat) :
    subtotal K (fun c => a*f c) = a * subtotal K f := by
  simp only [subtotal,Nat.mul_left_comm _ a,census_mul]

/-- Exact crossing ledger, valid also for a nonbinary weight stable on
retained productive lines and without a bound on the ambient SCCs. -/
theorem balance (cov : Double L) (w : Narrow L A) (st : Stable L A K) :
    108 * census 1 1 K + subtotal K (price L A) =
      108 * subtotal K (count L) + 108 * subtotal K (bare L A) := by
  let S i x := fee L A x * bit L A x i
  let B i x := 36 / degree L A x * owner L A i x
  let R i x := occupied L x * allAt i (tip L A i) x
  have t := congrArg (subtotal K) (funext (local_tab cov w))
  rw [plus,plus,plus,plus,times,times,times,times,sum_dirs S,sum_dirs B] at t
  have e := congrArg sumI (funext (remit_tip cov w st))
  rw [sumI_add] at e
  have r := congrArg sumI (funext (rebate cov st))
  rw [sumI_mul] at r
  have n : subtotal K (fun _ => 108) = 108 * census 1 1 K := by
    simp only [subtotal,Nat.mul_comm _ 108,census_mul]
  unfold price returned
  rw [plus,sum_dirs R]
  unfold R S B at *
  omega

end Ternary.Active.Refine.Cascade.Crossing
