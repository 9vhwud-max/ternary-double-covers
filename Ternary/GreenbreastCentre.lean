import Ternary.LeafbirdtailPreserve

/-! One ordinary copy of the centre at any guard depth. -/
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

def big : Side := .omitOne 2
def small : Side := .one 2

def centre : (r : Nat) → List (Box (4+r))
  | 0 => core6
  | r+1 => placeAll big (centre r)

def root : (r : Nat) → Sheet (4+r)
  | 0 => centreForm
  | r+1 => placeForm big (root r)

def plain : (r : Nat) → List (Box (4+r))
  | 0 => core5
  | r+1 => placeAll big (plain r) ++ placeAll small (plain r)

def remainingMasks : (r : Nat) → List (Box (4+r))
  | 0 => []
  | r+1 => placeAll big (remainingMasks r) ++ placeAll small (plain r)

theorem root_fit (r : Nat) : Starchaser.Fit (root r) (centre r) := by
  induction r with
  | zero => exact core_fit
  | succ r ih => exact place_fit big ih

theorem centre_twice (r : Nat) : Twice (centre r) := by
  induction r with
  | zero => exact core_twice
  | succ r ih => exact place_twice big ih

theorem plain_step (r : Nat) (x : Point (4+r+1)) :
    tally (plain (r+1)) x=tally (plain r) x.2 := by
  rw [plain,join_tally,place_tally,place_tally,←Nat.add_mul]
  have a : ∀ i : Fin 3, big.hit i+small.hit i=1 := by decide
  rw [a,Nat.one_mul]

end Ternary.Greenbreast
