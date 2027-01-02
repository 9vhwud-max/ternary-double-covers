import Ternary.IberisEnergySum

/-! The full energy is exactly the total singleton count times the cube volume. -/
namespace Ternary.IberisEnergy
open Cycle Lift
set_option maxHeartbeats 18790000
set_option maxRecDepth 18796

open Lower Chart FuchsiaRule FuchsiaSpread
open GentianHead (degree)
open GentianEdge (sid)
open GentianEnergy (gap energy)
open GentianVariance (singles all_sides variance)
open GentianVolume (volume vol_add)
open FuchsiaSelect (flag)
variable {n h R L : Nat} {B C : Box n} {A : List (Box n)} {x : Window n}
open IberisStars
open IberisDrift
theorem exact_energy (A : List (Box n)) :
    census 1 1 (pooled A)=total A singles*2^n := by
  rw [sum]
  have i (B : Box n) : census 1 1 (fun x => atSite x B)=singles B*2^n := variance true B
  simp only [i]
  induction A with
  | nil => simp
  | cons B A ih => rw [total_cons,total_cons,Nat.add_mul,ih]

end Ternary.IberisEnergy
