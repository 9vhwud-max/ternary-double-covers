import Ternary.HaloPrice

/-! A cold line requires three actual projected edges. -/
namespace Ternary.Halo
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip
set_option maxHeartbeats 2600000
variable {α : Type} (L : List α) (u v w : α → Side) (m : α → Nat)

def dark (j k : I) := if lineVal L u v w m j k = 0 then z L u v w m j k else 0
def darkSum := tri fun j => tri (dark L u v w m j)
def darkTotal := darkSum L u v w m + darkSum L v w u m + darkSum L w u v m

variable {A M : List α} {u v w : α → Side} {m : α → Nat}

theorem darkPrice (h : fits A M u v w m) :
    54 ≤ 2*dual A v w m + FlarePick.bill A u v w m + 6*FlarePick.bill M u v w m +
         6*darkSum A u v w m := by
  have t (j k) : 6 ≤ 2*marks A v w m j k + lineVal A u v w m j k +
      6*lineVal M u v w m j k + 6*dark A u v w m j k := by
    have := (line h j k).2
    have := (entry A u v w m 0 j k).2.2
    unfold dark;split <;> omega
  have r (j : I) : 18 ≤ 2*tri (marks A v w m j) + FlarePick.row A u v w m j +
      6*FlarePick.row M u v w m j + 6*tri (dark A u v w m j) := by
    have := t j 0;have := t j 1;have := t j 2
    simp only [FlarePick.row,tri];omega
  have := r 0;have := r 1;have := r 2
  have := (both A v w m).1
  have := (sums M u v w m).1
  have := (sums A u v w m).1
  simp only [darkSum,tri] at *
  omega

theorem coldSpot (h : fits A M u v w m) :
    162 + 4*tax A u v w m ≤ 24*(marked A m + marked M m) + 6*darkTotal A u v w m := by
  have := darkPrice h
  have := darkPrice (turn h)
  have := darkPrice (turn (turn h))
  have d := (discount A u v w m).1
  have e := (budget M u v w m).1
  have g : left M u v w m ≤ marked M m := by
    unfold left marked
    apply total_le;intro r _;unfold cheap;split <;> omega
  unfold lineSum at d
  unfold darkTotal
  omega

variable {d : Nat} {B N : List (Box (d+3))}

def coldRisk (B : List (Box (d+3))) :=
  census 1 1 (fun x => darkTotal B first second third (tailVol x))

theorem shortage (h : Mixed B N) :
    3*Gale.shortage B N ≤ coldRisk B ∧
    162*4^d+4*2^d*alpha B ≤ 24*2^d*(B.length+N.length) + 6*coldRisk B := by
  have a (x) := coldSpot (FlarePick.rows h x)
  constructor
  · have f (x) : 3*(7-qty B N x) ≤ darkTotal B first second third (tailVol x) := by
      have := a x;unfold qty data;omega
    have := census_mono 1 1 f
    rw [census_mul] at this
    exact this
  have b := census_mono 1 1 a
  simp only [census_add,census_const,census_mul,marksTotal,taxTotal,show 1+3*1=4 by rfl] at b
  unfold coldRisk
  grind

end Ternary.Halo
