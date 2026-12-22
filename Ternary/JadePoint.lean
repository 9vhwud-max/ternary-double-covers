import Ternary.JadeStrict
import Ternary.IrisGapParity
import Ternary.RealMixed

namespace Ternary.Jade
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode HaloClip IrisGap
open Active.Refine.Foot.Mixed (pointWindow point_count)
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+3))}

private def head3 (b : Box (d+3)) : Box 3 := (b.1,b.2.1,b.2.2.1,())

private def fibre (y : Point d) (L : List (Box (d+3))) : List (Box 3) :=
  (L.filter fun b => hit (tail b) y == 1).map head3

private theorem fibrePrice (y : Point d) (L : List (Box (d+3))) :
    (fibre y L).length = marked L (tailVol (pointWindow y)) ∧
    ∀ p : Point 3, tally (fibre y L) p = tally L (p.1,p.2.1,p.2.2.1,y) := by
  unfold marked
  induction L with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons b L ih =>
    have e : tailVol (pointWindow y) b % 2 = hit (tail b) y := by
      simpa [Active.count,oddHit,total,tally,tailVol] using point_count [tail b] y
    have w (p : Point 3) : hit b (p.1,p.2.1,p.2.2.1,y) =
        hit (head3 b) p * hit (tail b) y := by
      simp only [head3,hit,Nat.mul_one,Nat.mul_assoc];rfl
    rw [total_cons,e]
    rcases (show hit (tail b) y = 0 ∨ hit (tail b) y = 1 by omega) with z|z
    · have a : fibre y (b::L) = fibre y L := by simp [fibre,z]
      rw [a,ih.1,z,Nat.zero_add]
      refine ⟨rfl,fun p => ?_⟩
      rw [ih.2]
      simp only [tally,List.map_cons,List.sum_cons,w,z,Nat.mul_zero,Nat.zero_add]
    · have a : fibre y (b::L) = head3 b::fibre y L := by simp [fibre,z]
      rw [a,List.length_cons,ih.1,z,Nat.add_comm]
      refine ⟨rfl,fun p => ?_⟩
      simp only [tally,List.map_cons,List.sum_cons,w,z,Nat.mul_one]
      exact congrArg (fun t => hit (head3 b) p + t) (ih.2 p)

theorem pointPrice (h : Mixed A M) (y : Point d) :
    72 + data (pointWindow y) A ≤ 9 * qty A M (pointWindow y) := by
  have m : Mixed (fibre y A) (fibre y M) := by
    intro p; rw [(fibrePrice y A).2,(fibrePrice y M).2];exact h _
  unfold qty data
  rw [←(fibrePrice y A).1,←(fibrePrice y M).1]
  by_cases t : 0 < (fibre y A).length
  · have := strictThree m t;omega
  have := floorThree _ _ m;omega

private theorem atPoints {f g : Window d → Nat} (h : ∀ y, f (pointWindow y) ≤ g (pointWindow y)) :
    census 0 1 f ≤ census 1 1 g := by
  induction d with
  | zero => exact h ()
  | succ n ih =>
    have c (i : I) := ih (f:=fun x => f (some i,x)) (g:=fun x => g (some i,x))
      (fun y => h (i,y))
    have := c 0;have := c 1;have := c 2
    simp only [census,Nat.zero_mul,Nat.one_mul,Nat.zero_add,census_add]
    omega

def weight (A : List (Box (d+3))) := total A (fun b => 2^pairs (tail b))

theorem massPoint (A : List (Box (d+3))) :
    census 0 1 (fun x => data x A) = weight A := by
  induction A with
  | nil => simp [data,marked,weight,census_const]
  | cons b A ih =>
    unfold data marked tailVol at *
    simp only [total_cons,census_add,ih,odd_box,Nat.mul_one,Nat.zero_add,Nat.one_pow]
    rfl

private theorem surplus (q : Nat) : 8 + 2*(q-8) ≤ err q + q := by
  by_cases t : q < 8
  · rcases (show q=0∨q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ q by omega)
  unfold err
  simp only [Nat.add_mul,Nat.mul_add]
  by_cases z : k=0
  · subst k;decide
  have := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
  omega

theorem pointEnergy (h : Mixed A M) {g : Nat} (e : A.length+M.length+g=8*2^d) :
    9*g*2^d + 2*weight A ≤ 9 * energy A M := by
  have p := atPoints (f:=fun x => data x A) (g:=fun x => 9*(qty A M x-8))
    (fun y => by have := pointPrice h y;omega)
  rw [massPoint,census_mul] at p
  have s := census_mono 1 1 (fun x => surplus (qty A M x))
  rw [census_add,census_const,census_mul,census_add,quantity,show 1+3*1=2*2 by rfl,Nat.mul_pow] at s
  have := congrArg (fun t => 2^d*t) e
  unfold energy
  grind

theorem pointGap (h : Mixed A M) {g : Nat} (e : A.length+M.length+g=8*2^d) :
    9*(A.length+M.length)^2 + 9*g*2^d + 2*weight A ≤ 9*(overlapMass A M + g*g) := by
  have := pointEnergy h e
  have := IrisGap.identity A M e
  omega

end Ternary.Jade
