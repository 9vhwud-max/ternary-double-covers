import Ternary.GreyshrikeTriple

/-! Exact mask lengths for a continuation with two children. -/
namespace Ternary.Helmetbird
open Cycle Lift
set_option maxHeartbeats 6380000
set_option maxRecDepth 6386

open Reedtail Greyshrike
variable {d t : Nat}

/-- A continuation of one live occurrence, in an arbitrary region. -/
def Works (a : Box d) (E : List (Box d)) (k : Nat) : Prop :=
  ∃ S M : List (Box d), S.length = 1+k ∧ M.length+k = E.length ∧
    ∀ x, tally S x + 2*tally M x = hit a x + 2*tally E x

theorem idle (a : Box d) : Works a [] 0 := by
  refine ⟨[a], [], rfl, rfl, ?_⟩
  intro x
  rw [tally_one]

def bill (a b : Box t) (l r : Box d) (X Y : List (Box d)) :=
  trio b l r :: (cube [a,b] X [r] ++ cube [a,b] [l] Y)

def runS (p q : Box t) (l r : Box d) (S W : List (Box d)) :=
  cube [p] S [r] ++ cube [q] [l] W

def runM (p q e f : Box t) (l r : Box d) (M Z X Y : List (Box d)) :=
  (cube [p] M [r] ++ cube [q] [l] Z) ++ (cube [e] X [r] ++ cube [f] [l] Y)

theorem bill_length (a b : Box t) (l r : Box d) (X Y : List (Box d)) :
    (bill a b l r X Y).length = 1+2*X.length+2*Y.length := by
  simp [bill,cube_length]; omega

theorem countS (p q : Box t) (l r : Box d) (S W : List (Box d)) :
    (runS p q l r S W).length = S.length+W.length := by
  simp [runS,cube_length]

theorem countM (p q e f : Box t) (l r : Box d) (M Z X Y : List (Box d)) :
    (runM p q e f l r M Z X Y).length = (M.length+Z.length)+(X.length+Y.length) := by
  simp [runM,cube_length,Nat.add_assoc]

end Ternary.Helmetbird
