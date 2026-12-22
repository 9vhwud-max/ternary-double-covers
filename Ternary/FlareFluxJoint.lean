import Ternary.FlareFluxNorm

/-! Price arbitrary groups separately; all prices here are in quarters.
No parity assumption is needed for the full exterior family. -/
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

variable {A S M B C : List (Box (d+3))}

def Offered (S : List (Box (d+3))) (r : Nat) :=
  2*census 1 1 (fun x => Flare.norm (tr S x)) ≤ 2^d*r

def maskFee (M : List (Box (d+3))) :=
  total M (Flare.mask EmberPattern.first second EmberPattern.third)

def boxFee (S : List (Box (d+3))) :=
  total S (Flare.raw EmberPattern.first second EmberPattern.third)

theorem rawPrice (S : List (Box (d+3))) : Offered S (boxFee S) := by
  have a (x : Window d) : Flare.norm (tr S x) ≤
      Flare.due EmberPattern.first second EmberPattern.third S [] x := by
    have t := Flare.normSum EmberPattern.first second EmberPattern.third S [] x
    have e : Flare.residue EmberPattern.first second EmberPattern.third S [] x = tr S x := by
      funext i j k;simp [Flare.residue,tr,arr]
    rw [e] at t;exact t
  have b := Nat.mul_le_mul_left 2 (census_mono 1 1 a)
  rw [Flare.totalCost,Flare.taxes,total_nil,Nat.add_zero,Nat.mul_comm] at b
  rw [Offered,boxFee,Nat.mul_comm (2^d)];simpa only [Nat.mul_comm] using b

theorem graphPrice (l : Legal (panel S)) (r : Legal (rotate (panel S))) :
    Offered S (2*units S) := by
  have a (x : Window d) : Flare.norm (tr S x) ≤ tender (panel S) x := by
    rw [trEq];exact graphNorm _ _ l r
  rw [Offered,Nat.mul_left_comm (2^d)]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans (census_mono 1 1 a) (tenderTotal S))

theorem groupPrice (l : Legal (panel S)) (r : Legal (rotate (panel S))) :
    Offered S (min (boxFee S) (2*units S)) := by
  rcases Nat.le_total (boxFee S) (2*units S) with b|b
  · rw [Nat.min_eq_left b];exact rawPrice S
  rw [Nat.min_eq_right b];exact graphPrice l r

theorem merge {r s : Nat} (p : Offered B r) (q : Offered C s) : Offered (B++C) (r+s) := by
  have h (x : Window d) : Flare.norm (tr (B++C) x) ≤ Flare.norm (tr B x) + Flare.norm (tr C x) := by
    have a : tr (B++C) x = fun i j k => tr B x i j k + tr C x i j k := by
      funext i j k;simp [tr,arr,total]
    rw [a];exact Flare.sub _ _
  have a := Nat.mul_le_mul_left 2 (census_mono 1 1 h)
  rw [census_add,Nat.mul_add] at a
  rw [Offered,Nat.mul_add]
  exact Nat.le_trans a (Nat.add_le_add p q)

theorem metered (h : Mixed (A++S) M) (p : Pairs A) {r : Nat} (q : Offered S r) :
    36*2^d ≤ 4*A.length + r + maskFee M := by
  let u := @EmberPattern.first d
  let v := @EmberPattern.second d
  let w := @EmberPattern.third d
  have f (x : Window d) : 18 ≤ 2*marked A (tailVol x) + Flare.norm (tr S x) +
      Flare.due u v w [] M x := by
    have e : Flare.sheet A u v w (tailVol x) (Flare.residue u v w S M x) := by
      intro i j k
      have a := windowEq h x i j k
      rw [←trEq,←trEq,Nat.add_assoc] at a
      exact a
    have a := Flare.localPrice (fun b z => (p b z).1) (fun b z => (p b z).2.1)
      (fun b z => (p b z).2.2) e
    have t : Flare.residue u v w S M x = fun i j k =>
        tr S x i j k + Flare.residue u v w [] M x i j k := by
      funext i j k;simp only [Flare.residue,tr,arr,total_nil,Nat.zero_add];rfl
    have y := Flare.sub (tr S x) (Flare.residue u v w [] M x)
    rw [←t] at y
    have b := Flare.normSum u v w [] M x
    have g : Flare.price2 (Flare.residue u v w S M x) ≤ Flare.norm (Flare.residue u v w S M x) := by
      unfold Flare.price2 Flare.norm;split <;> omega
    omega
  have t := Nat.mul_le_mul_left 2 (census_mono 1 1 f)
  rw [census_const,census_add,census_add,census_mul,marksTotal,Nat.mul_add,
      Flare.totalCost,Flare.taxes,total_nil,Nat.zero_add] at t
  unfold Offered at q
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [show 2^d * (36*2^d) = 2*(18*((1+3*1)^d)) by
    rw [show (1+3*1)=2*2 by rfl,Nat.mul_pow];grind,
    Nat.mul_add, Nat.mul_add,Nat.mul_left_comm (2^d) 4,Nat.mul_comm (2^d) (maskFee M)]
  change _ ≤ _ + total M (Flare.mask u v w) * 2^d
  omega

theorem fullPrice (h : Mixed (A++S) M) (p : Pairs A) :
    36*2^d ≤ 4*A.length + 2*units S + maskFee M :=
  metered h p (graphPrice (laws h p).1 (laws h p).2)

theorem lower (h : Mixed (A++S) M) (p : Pairs A)
    (budget : 2*units S + maskFee M ≤ 4*(S.length + M.length + 2^d)) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have := fullPrice h p
  rw [Nat.pow_add,List.length_append];omega

theorem necessary (h : Mixed (A++S) M) (p : Pairs A) {r k : Nat}
    (gap : (A++S).length + M.length + k = 2^(d+3)) (q : Offered S r) :
    4*(S.length + M.length + 2^d + k) ≤ r + maskFee M := by
  have := metered h p q
  rw [List.length_append,Nat.pow_add] at gap
  omega

end Ternary.FlareFlux
