import Ternary.BluebreastWings

/-! The wings complement the central mask list on every atom. -/
namespace Ternary.Bluebreast
open Lower Chart
set_option maxHeartbeats 6150000
set_option maxRecDepth 6156

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing
open Leafbirdtail
open Greenbreast

theorem wing_total (r : Nat) (m : Bool) (x : Point (4+r)) :
    tally (wings r m).flatten x+2*tally (balance r m) x+2*tally (plain r) x=2 := by
  induction r generalizing m with
  | zero =>
    rw [wings,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact wing_value m x
  | succ r ih =>
    rw [wings,List.flatten_append,join_tally,place_flatten,place_flatten,
      balance,join_tally,plain_step]
    simp only [place_tally]
    have a := ih false x.2
    have b := ih true x.2
    have t : ∀ i : Fin 3, (lo.hit i=0 ∧ hi.hit i=1) ∨
        (lo.hit i=1 ∧ hi.hit i=0) := by decide
    rcases t x.1 with ⟨u,v⟩|⟨u,v⟩ <;> simp only [u,v,Nat.zero_mul,Nat.one_mul,
      Nat.zero_add,Nat.add_zero] <;> assumption

theorem wing_counts (r : Nat) (m : Bool) :
    (wings r m).flatten.length=4*2^r ∧ (balance r m).length=8*2^r ∧
    (labels r m).length=2^r ∧ (wings r m).length=2^r := by
  induction r generalizing m with
  | zero => cases m <;> decide
  | succ r ih =>
    have a := ih false
    have b := ih true
    simp only [wings,balance,labels,List.flatten_append,List.length_append,
      place_flatten,fixed_length,Nat.pow_succ]
    simp only [placeRows,placeLabels,List.length_map]
    omega

end Ternary.Bluebreast
