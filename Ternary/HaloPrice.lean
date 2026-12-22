import Ternary.HaloBill
import Ternary.HaloPureSwap

/-! A pointwise control of the capped price and of the shortfall. -/
namespace Ternary.Halo
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip
set_option maxHeartbeats 2800000
variable {α : Type} {A M : List α} {u v w : α → Side} {m : α → Nat}

private theorem small (f : I → Nat) (i : I) : f i ≤ tri f := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i;decide) with rfl|rfl|rfl <;>
    unfold tri <;> omega

theorem halves (a : single A u m = 0) (c : charge A u v w m = 0) (j k : I) :
    lineVal A u v w (fun b => m b/2) j k %2 = 0 := by
  have q := (unitSize A u v w m j).2 k
  have := (audit A u v m j).1
  have z0 : z A u v w m j k ≤ charge A u v w m :=
    Nat.le_trans (small _ k) (small (fun i => tri (z A u v w m i)) j)
  have := half A u v w m j k
  have := half A u v w (fun b => m b/2) j k
  unfold z at z0
  omega

variable {d : Nat} {B N : List (Box (d+3))}

def events (B : List (Box (d+3))) (x : Window d) := faults B first second third (tailVol x)
def risk (B : List (Box (d+3))) := census 1 1 (events B)

theorem localCost (h : Mixed B N) (x : Window d) :
    3*(7-qty B N x) ≤ events B x ∧ localGap B N x ≤ 6*events B x := by
  have t := price (FlarePick.rows h x)
  unfold events qty data localGap
  unfold qty data
  constructor
  · omega
  by_cases a : tax B first second third (tailVol x) = 0 ∧
      faults B first second third (tailVol x) = 0
  · have r := (discount B first second third (tailVol x)).2
    unfold faults at a
    have p := HaloPure.pureCap h x a.1 (halves (by omega) (by omega))
      (halves (by omega) (by omega)) (halves (by omega) (by omega))
    unfold data at p
    omega
  by_cases b : faults B first second third (tailVol x) ≤ 1
  · omega
  omega

theorem arbitrary (h : Mixed B N) :
    3*Gale.shortage B N ≤ risk B ∧ priceGap B N ≤ 6*risk B := by
  have t := census_mono 1 1 (fun x => (localCost h x).1)
  have u := census_mono 1 1 (fun x => (localCost h x).2)
  rw [census_mul] at t u
  exact ⟨t,u⟩

theorem beyond (lo : Floor (d+2)) (h : Mixed B N) (big : 5000000 ≤ d)
    (budget : 24*risk B ≤ 4^d) : 159*2^(d+3) < 160*(B.length+N.length) := by
  apply beyondPrice lo h big
  have := arbitrary h
  omega

end Ternary.Halo
