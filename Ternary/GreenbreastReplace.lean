import Ternary.GreenbreastCentre

/-! Exact restoration by masks away from the central guard cell. -/
namespace Ternary.Greenbreast
open Lower Chart
set_option maxHeartbeats 6140000
set_option maxRecDepth 6146

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing
open Leafbirdtail

theorem central_swap (r : Nat) (x : Point (4+r)) :
    tally (centre r) x+2*tally (remainingMasks r) x=2*tally (plain r) x := by
  induction r with
  | zero =>
    change tally core6 x+2*0=2*tally core5 x
    rw [core_value];rfl
  | succ r ih =>
    rw [centre,remainingMasks,plain,join_tally,join_tally]
    simp only [place_tally]
    have b := ih x.2
    grind

theorem central_counts (r : Nat) :
    (centre r).length=6 ∧ (plain r).length=5*2^r ∧ (remainingMasks r).length+5=5*2^r := by
  induction r with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ r ih =>
    simp only [centre,plain,remainingMasks,List.length_append,fixed_length,Nat.pow_succ]
    omega

end Ternary.Greenbreast
