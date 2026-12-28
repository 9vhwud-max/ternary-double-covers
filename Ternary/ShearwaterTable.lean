import Ternary.ShearwaterTest

/-! A full singleton class in its own letter is the only numerical escape. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open MintDual

def RowOK (n f b x : Nat) := x≤n ∧ x≠1 ∧ b≤limit n f x

theorem table {n x y z f b : Nat} (s : 10≤n ∧ n≤12)
    (l : 3≤f) (u : 3*b+f≤n) (e : f+(x+y+z)=2*n)
    (p : RowOK n f b x) (q : RowOK n f b y) (r : RowOK n f b z) :
    basic f+(rate x+rate y+rate z)+16*b<32*n ∨
      (f=n ∧ (x=n ∨ y=n ∨ z=n)) := by
  unfold RowOK at *
  have g : verify n x y z=true := by
    rcases show n=10 ∨ n=11 ∨ n=12 by omega with rfl|rfl|rfl
    · exact at_ten ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    · exact at_eleven ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
    exact at_twelve ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩
  unfold verify at g
  rw [ite_eq_left (by omega),show 2*n-(x+y+z)=f by omega] at g
  simp only [decide_eq_true_eq] at g
  omega

end Ternary.Shearwater
