import Ternary.DunlinRows

/-! Transport an exact depth count and the six-dimensional rate. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

open Sora Myrtle
open Hazel (sumCuts)
variable {d : Nat}

def dep (L : List (Box d)) := (2*d-2)*L.length-W L

theorem ticks {L : List (Box d)} {n : Nat} (c : Depth d n) (h : Double L) :
    dep L + W L=(2*d-2)*L.length ∧ n≤dep L := by
  have := c L h
  unfold dep; omega

theorem depth_total {L : List (Box d)} (h : Double L) (hi : W L ≤ (2*d-2)*L.length)
    (u : ∀ k : Fin (d+1), curve d k.val+2^(d-1)*(d+k.val)=2^k.val+2^(d-1)*(2*d-2)) :
    total L (fun x => curve d (pairs x)) = 2*3^d+2^(d-1)*dep L := by
  have g : (fun b : Box d => curve d (pairs b)+2^(d-1)*(d+pairs b)) =
      fun b => 2^pairs b+2^(d-1)*(2*d-2) := by
    funext b; exact u ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩
  have r := congrArg (total L) g
  rw [total_plus,total_plus,total_scale,volume h,total_const,Nat.mul_assoc] at r
  have w := congrArg (fun t => 2^(d-1)*t) (Nat.sub_add_cancel hi)
  change 2^(d-1)*(dep L+W L)=2^(d-1)*((2*d-2)*L.length) at w
  rw [Nat.mul_add,W] at w
  omega

theorem integrate {f g : List (Box d) → Nat} {L : List (Box (d+1))}
    (h : Double L) (u : ∀ B, Double B → f B≤g B) :
    sumCuts f L≤sumCuts g L := by
  apply sumI_mono; intro i
  exact Nat.add_le_add
    (Nat.add_le_add (u _ (restrict_double h i 0)) (u _ (restrict_double h i 1)))
    (u _ (restrict_double h i 2))

theorem constant (L : List (Box (d+1))) (n : Nat) :
    sumCuts (fun _ => n) L = 3*(d+1)*n := by
  change sumI (fun _ : Fin (d+1) => n+n+n) = _
  have e : n+n+n = (3*n)*1 := by omega
  rw [e,sumI_mul,sumOne,Nat.mul_right_comm]

theorem rate_sum (L : List (Box 8)) :
    sumCuts (sumCuts rate) L =
      total L (fun b => Yarrow.step 8 (Yarrow.step 7 (tariff 14 10 6 3 1)) (pairs b)) := by
  have r : rate = fun H => total H (fun b => tariff 14 10 6 3 1 (pairs b)) := by
    funext H
    simp only [tariff,total_plus,total_scale]
    unfold rate
    change _ = 14*C H 0+10*C H 1+6*C H 2+3*C H 3+1*C H 4
    rw [Nat.one_mul]
  have g : sumCuts rate = fun B => total B (fun b =>
      Yarrow.step 7 (tariff 14 10 6 3 1) (pairs b)) := by
    rw [r]; funext B; exact Yarrow.sections (tariff 14 10 6 3 1) B
  rw [g]
  exact Yarrow.sections (Yarrow.step 7 (tariff 14 10 6 3 1)) L

end Ternary.Dunlin
