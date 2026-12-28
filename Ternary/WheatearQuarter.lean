import Ternary.WheatearRigidity

/-! Every overrun costs at most a quarter; every attaining group is a panel. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

theorem equality_panel (p : Twice A) (s : A.length≤13)
    (g : 2^d*A.length≤CometCore.weight A) : Panel A := by
  by_cases q : A.length≤12
  · exact (Shearwater.twelve d _ p q).2 g
  have u : A.length=13 := by omega
  rw [u,Nat.mul_comm] at g
  have := Nat.two_pow_pos d
  exact rigidity p u (by omega)

def overrun (A : List (Box d)) := if 2^d*A.length<CometCore.weight A then 1 else 0

theorem quarter (p : Twice A) (s : A.length≤13) :
    4*CometCore.weight A≤2^d*(4*A.length+overrun A) := by
  unfold overrun;split
  · next e =>
    have l : A.length=13 := by
      by_cases k : A.length≤12
      · have := (Shearwater.twelve d _ p k).1;omega
      omega
    have u := all_prices d _ p s
    rw [l,show peak 13=212 by decide,Nat.mul_comm] at u
    rw [l,Nat.mul_comm];omega
  rw [Nat.add_zero,Nat.mul_left_comm]
  omega

theorem costly (p : Twice A) (s : A.length≤13) (h : overrun A=1) :
    A.length=13 ∧ Panel A ∧ 2^d*A.length<CometCore.weight A := by
  have t : 2^d*A.length<CometCore.weight A := by
    unfold overrun at h;split at h <;> omega
  refine ⟨?_,equality_panel p s (by omega),t⟩
  by_cases k : A.length≤12
  · have := (Shearwater.twelve d _ p k).1;omega
  omega

end Ternary.Wheatear
