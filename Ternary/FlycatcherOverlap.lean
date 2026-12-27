import Ternary.FlycatcherCheck

/-! A six-axis cross and the effect of changing its final slot. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def leftHead : Sheet 6 :=
  (none,none,some (.one 0),some (.one 1),none,none,())

def rightHead : Sheet 6 :=
  (some (.one 1),some (.one 2),none,none,none,none,())

def clipped : Sheet 6 :=
  (some (.one 1),some (.one 2),none,none,none,some (.one 0),())

theorem compatible : Agree false leftHead false rightHead :=
  (test_iff _ _ _ _).mp (by decide +kernel)

theorem incompatible : ¬Agree false leftHead false clipped :=
  fun h => (by decide +kernel : test false leftHead false clipped ≠ true)
    ((test_iff _ _ _ _).mpr h)

theorem overlapping {A : List (List (Box 6))} {M : List (Box 6)}
    (h : DawnMix.Mixed A.flatten M) (he : Solid A)
    (hg : ∀ C∈A, (∀ b∈C, Matches leftHead b) ∨ (∀ b∈C, Matches rightHead b)) :
    64+groups A ≤ A.flatten.length+M.length :=
  two_templates h he compatible hg

end Ternary.Flycatcher
