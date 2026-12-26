import Ternary.YellowlegSplit

/-! The antisymmetric part of a complement-invariant function has zero sum. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

/-- A complement and its effect on the first two levels. -/
def flipAll : {d : Nat} → G d → G d
  | 0,_ => ()
  | _+1,x => (!x.1, flipAll x.2)

theorem flip_sum_all (f : G d → Nat) :
    total (Lapwing.group d) (fun x => f (flipAll x)) = total (Lapwing.group d) f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fork,fork]
    simp only [flipAll,Bool.not_true,Bool.not_false]
    rw [ih (fun x => f (true,x)),ih (fun x => f (false,x)),Nat.add_comm]

def Invariant (f : Field d) := ∀ x, f (flipAll x) = f x

theorem inv_part {f : Field (d+1)} (h : Invariant f) : Invariant (evenPart f) := by
  intro x
  have a : f (false,flipAll x) = f (true,x) := h (true,x)
  have b : f (true,flipAll x) = f (false,x) := h (false,x)
  simp only [evenPart,addF,addB,cutF,a,b]
  rw [Nat.add_comm,Nat.add_comm (f (true,x)).2]

theorem odd_center {f : Field (d+1)} (h : Invariant f) : mag (center (oddPart f)) = 0 := by
  have a : center (cutF f true) = center (cutF f false) := by
    have e (x : G d) : f (true,x) = f (false,flipAll x) := (h (true,x)).symm
    unfold center cutF
    simp only [e]
    rw [flip_sum_all (fun x => (f (false,x)).1),flip_sum_all (fun x => (f (false,x)).2)]
  have b : center (oddPart f) = subB (center (cutF f false)) (center (cutF f true)) := by
    simp only [center,oddPart,subF,subB,total_plus]
  rw [b,a]
  apply zero_mag
  exact Nat.add_comm _ _

end Ternary.Yellowleg
