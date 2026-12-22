import Ternary.GaleLocal

/-! A joint account with the exact cost of reuse along fixed letters. -/
namespace Ternary.Gale
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+3))}

def reuse (f : Window d → Nat) :=
  sumI fun i : Fin d => census 1 1 (fun x => if axis x i = none then 0 else f x)

theorem transportCost (f : Window d → Nat) :
    census 1 1 (influx f) = reuse f ∧ reuse f ≤ d*census 1 1 f := by
  have e (i : Fin d) := Chart.transport 1 1 i f
  simp only [Nat.one_mul] at e
  constructor
  · unfold influx reuse
    rw [census_sumI]
    simp only [e]
  have const (n a : Nat) : sumI (fun _ : Fin n => a) = n*a := by
    induction n with
    | zero => simp [sumI]
    | succ n ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]
  rw [←const d]
  apply sumI_mono
  intro i
  apply census_mono;intro x
  split <;> omega

theorem qtyCount (A M : List (Box (d+3))) :
    census 1 1 (qty A M) = 2^d*(A.length+M.length) := by
  unfold qty data
  rw [census_add,marksTotal,marksTotal,Nat.mul_add]

theorem reserve (h : Mixed A M) (p : Pairs A) :
    census 1 1 (heat A M) + 3*2^d*free M ≤ census 1 1 (GaleTie.gap A M) := by
  have e (x) : heat A M x + 3*marked M (tailVol x) ≤
      GaleTie.gap A M x + 3*left M first second third (tailVol x) := by
    have a := (localPrice h p x).2.2.2.2
    have b := (GaleTie.band h p x).1
    unfold core Gale.fee at a;unfold qty at b
    omega
  have t := census_mono 1 1 e
  rw [census_add,census_mul,marksTotal,census_add,census_mul,plainTotal,←counts M,
    Nat.mul_add,Nat.mul_add] at t
  rw [Nat.mul_assoc]
  omega

theorem identity (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) :
    117*4^d + 2*2^d*excess A M + census 1 1 (GaleTie.gap A M) =
      15*2^d*(A.length+M.length) := by
  have e := congrArg (census 1 1) (funext fun x => (GaleTie.band h p x).1)
  rw [census_add,census_const,census_add,census_mul,census_mul,qtyCount,taxTotal] at e
  have t : 36*2^d + alpha M + excess A M = 6*(A.length+M.length) := by
    unfold excess;have := alphaBudget lo h p;omega
  have := congrArg (fun k => 2^d*k) t
  rw [show 1+3*1=4 by rfl] at e
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at *
  grind

theorem joint (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) :
    144*4^d + 2*2^d*excess A M ≤
      18*2^d*(A.length+M.length) + reuse (heat A M) := by
  have a := census_mono 1 1 (settlement h p)
  rw [census_const,census_add,census_add,census_mul,qtyCount,
    (transportCost (heat A M)).1,show 1+3*1=4 by rfl] at a
  have := identity lo h p
  grind

theorem compensated (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A)
    (pay : reuse (heat A M) ≤ 2*2^d*excess A M) :
    2^(d+3) ≤ A.length + M.length := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 18*2^d by have := Nat.two_pow_pos d;omega)
  have e := joint lo h p
  rw [Nat.pow_add,show 18*2^d*(2^d*2^3)=144*4^d by
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]];grind]
  omega

theorem tightPrice (h : Mixed A M) (p : Pairs A)
    (tight : ∀ y, 3*core A M y + 2*Gale.fee M y = 45) :
    2^(d+3) ≤ A.length + M.length := by
  have a := census_mono 1 1 (noMixture h p tight)
  rw [census_const,qtyCount,show 1+3*1=2*2 by rfl,Nat.mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.pow_add];grind

theorem gain (lo : Floor (d+2)) (h : Mixed A M) (p : Pairs A) :
    (117*d+144)*2^d + 2*(d+1)*excess A M + 3*d*free M ≤
      (15*d+18)*(A.length+M.length) := by
  have e := joint lo h p
  have t := (transportCost (heat A M)).2
  have r := Nat.mul_le_mul_left d (reserve h p)
  have a := congrArg (fun q => d*q) (identity lo h p)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at e a
  grind

end Ternary.Gale
