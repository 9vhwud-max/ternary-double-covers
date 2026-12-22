import Ternary.IrisDistBall

/-! Two levels of optimality. At the second level the number of masks
is minimized among the minimizers of total price. -/
namespace Ternary.JadeDist
open DawnMix Beacon Active.Refine.Foot.Offset.Carrier
variable {d : Nat}

def Optimal (A M : List (Box d)) :=
  Mixed A M ∧ ∀ X Y : List (Box d), Mixed X Y → A.length + M.length ≤ X.length + Y.length

def Tight (A M : List (Box d)) :=
  Optimal A M ∧ ∀ X Y : List (Box d), Mixed X Y →
    X.length + Y.length = A.length + M.length → M.length ≤ Y.length

def Touch (b c : Box d) := ∃ x, hit b x = 1 ∧ hit c x = 1
def Edge (b c : Box d) := dist b c = 1 ∧ 0 < jointSize b c

end Ternary.JadeDist
