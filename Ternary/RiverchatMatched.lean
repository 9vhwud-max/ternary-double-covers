import Ternary.RiverchatSlice

/-! A cancelled pair stays indistinguishable on every smaller window. -/
namespace Ternary.Riverchat
open Lower Chart
set_option maxHeartbeats 3830000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def matched (x : Window d) (b c : Box d) : Nat :=
  if vol x b=2 ∧ vol x c=2 ∧ trace x b c=2 then 1 else 0

def twin (x : Window d) (b : Box d) : Nat := if vol x b=2 then 1 else 0

theorem symmetry (x : Window d) (b c : Box d) :
    matched x b c=matched x c b := by
  rw [matched,matched,CometInd.swap x b c]
  simp only [and_left_comm]

theorem diagonal (x : Window d) (b : Box d) : matched x b b=twin x b := by
  simp [matched,twin,loop]

theorem split_mass (x : Window d) (b c : Box d) :
    vol x b=trace x b c+mass x (fun p => hit b p-inter b c p) := by
  have v : hit b=fun p => inter b c p + (hit b p-inter b c p) := by
    funext p
    rcases hitBit c p with z|z <;> simp [inter,z]
  rw [← mass_hit x b]
  exact (congrArg (mass x) v).trans (mass_add _ _ _)

theorem inside_eq (s : Inside y x) (t : vol x b=trace x b c) : vol y b=trace y b c := by
  have q := split_mass x b c
  have := s (fun p => hit b p-inter b c p)
  rw [split_mass y b c]
  omega

theorem same_mass (s : Inside y x) (t : matched x b c≠0) : vol y b=vol y c := by
  unfold matched at t
  split at t
  · rename_i h
    rw [inside_eq s (h.1.trans h.2.2.symm),CometInd.swap]
    exact (inside_eq s (by rw [CometInd.swap,h.2.1,h.2.2])).symm
  contradiction

end Ternary.Riverchat
