import Ternary.BalanceSpreadWeights

/-! A signed cap for each slot refutes a three-axis budget. -/
namespace Ternary.BalanceSpread
open Cycle Lift
set_option maxHeartbeats 8430000
set_option maxRecDepth 8436

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
def Test (A : Profile) (S : Six → Bool) (F : Data) (T : Nat) :=
  (∀ x : Cell, 3*T≤2*sum6 (fun s => applyAt (F s) (A s) x)) ∧
    sum6 (fun s => mass (F s))≤9*T ∧ ∀ s, Signed T (F s) (S s)

def Cap (l : Fees) (D k : Nat) (t : Cell) (s : Bool) :=
  ∀ T F, Signed T F s → charge l (applyAt F t)+k*T≤D*mass F

theorem six (l : Fees) (f : Six → Cell → Nat) :
    charge l (fun x => sum6 (fun s => f s x))=sum6 (fun s => charge l (f s)) := by
  simp only [sum6,add]

theorem refute {A : Profile} {S : Six → Bool} {F : Data} {T : Nat}
    (z : 0<T) (p : Test A S F T)
    (l : Fees) (D : Nat) (k : Six → Nat)
    (q : ∀ s, Cap l D (k s) (A s) (S s))
    (a : 18*D<3*scale l+2*sum6 k) : False := by
  obtain ⟨u,v,w⟩ := p
  have b := floor l _ T u
  rw [six l (fun s => applyAt (F s) (A s))] at b
  have m := sum_le _ _ (fun s => q s T (F s) (w s))
  rw [sum_add,sum_mul] at m
  have h : sum6 (fun s => k s*T)=sum6 k*T := by simp only [sum6,Nat.add_mul]
  rw [h] at m
  have y := Nat.mul_le_mul_left D v
  have g := Nat.mul_lt_mul_of_pos_right a z
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm 3] at g
  rw [Nat.mul_left_comm D 9] at y
  omega

end Ternary.BalanceSpread
