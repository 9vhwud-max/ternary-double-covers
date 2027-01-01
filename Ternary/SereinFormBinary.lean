import Ternary.SereinWordDetect

/-! An alternating product on pairs of binary words. -/
namespace Ternary.SereinForm
open Cycle Lift
set_option maxHeartbeats 11240000
set_option maxRecDepth 11246

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
abbrev V (d : Nat) := Col d

def base (d : Nat) : V d := (zeroG d,zeroG d)
def plus (x y : V d) : V d := (op x.1 y.1,op x.2 y.2)
def form (x y : V d) := dot x.1 y.2 ^^ dot x.2 y.1

theorem alt (x : V d) : form x x=false := by
  unfold form
  rw [SereinWord.comm]
  simp

theorem flip (x y : V d) : form x y=form y x := by
  unfold form
  rw [SereinWord.comm x.1 y.2,SereinWord.comm x.2 y.1,Bool.xor_comm]

theorem right (x y z : V d) : form x (plus y z)=(form x y ^^ form x z) := by
  simp only [form,plus,SereinWord.add]
  exact (show ∀ a b c e : Bool, ((a ^^ b) ^^ (c ^^ e))=((a ^^ c) ^^ (b ^^ e))
    by decide) _ _ _ _

theorem left (x y z : V d) : form (plus x y) z=(form x z ^^ form y z) := by
  rw [flip,right,flip z x,flip z y]

theorem flat (x : V d) : form x (base d)=false := by
  simp [form,base,SereinWord.rightZero]

end Ternary.SereinForm
