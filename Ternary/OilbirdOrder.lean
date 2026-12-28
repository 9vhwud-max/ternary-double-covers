import Ternary.OilbirdFour

/-! A template triple which needs more than static ordering. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def sideOf (b : Bool) : Option Side := if b then none else some (.one 0)
def pattern (a b c d : Bool) : Sheet 4 := (sideOf a,sideOf b,sideOf c,sideOf d,())
def num (a : Bool) : Nat := if a then 1 else 0

def staticTest (a b c d : Bool) :=
  test false (Goldcrest.free 4) false (pattern a b c d) &&
  test false (Goldcrest.free 4) false (pattern (!a) (!b) (!c) (!d))

/-- Free everywhere, two free slots, and the complementary two:
not one of the six possible orders passes the old pairwise test. -/
theorem no_static : ∀ a b c d : Bool, num a+num b+num c+num d=2 →
    staticTest a b c d=false := by decide +kernel

theorem all_orders (a b c d : Bool) (h : num a+num b+num c+num d=2) :
    ¬(Agree false (Goldcrest.free 4) false (pattern a b c d) ∧
      Agree false (Goldcrest.free 4) false (pattern (!a) (!b) (!c) (!d))) := by
  rw [←test_iff,←test_iff,←Bool.and_eq_true]
  exact Bool.eq_false_iff.mp (no_static _ _ _ _ h)

end Ternary.Oilbird
