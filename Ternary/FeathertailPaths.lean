import Ternary.FeathertailDetermine

/-! A left and a right witness persist through all positive guard depths. -/
namespace Ternary.Feathertail
open Lower Chart
set_option maxHeartbeats 6210000
set_option maxRecDepth 6216

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}
open Sootywing
open Leafbirdtail
open Greenbreast
open Bluebreast
open Greycap
open Thrushlet
open Flamefinch
open Pearleye
open Peregrinus
open Blueplume

def lastForm : (r : Nat) → Sheet (4+r) → Sheet 4
  | 0, f => f
  | r+1, f => lastForm r f.2

def path : (r : Nat) → Bool → List (Box (4+r))
  | 0, m => arm m
  | r+1, m => placeAll (if m then hi else lo) (path r m)

theorem path_mem (r : Nat) (m : Bool) : path r m ∈ wings r m := by
  induction r with
  | zero => exact List.mem_cons_self
  | succ r ih =>
    rw [wings]
    cases m
    · exact List.mem_append.mpr (.inl (List.mem_map_of_mem ih))
    exact List.mem_append.mpr (.inr (List.mem_map_of_mem ih))

theorem lower_fit {f : Sheet (d+1)} {s : Side}
    (a : Starchaser.Fit f (placeAll s A)) : Starchaser.Fit f.2 A := by
  intro b h
  exact (a (placeBox s b) (List.mem_map_of_mem h)).2

theorem central_tail {r} {f : Sheet (4+r)} (h : Starchaser.Fit f (centre r)) :
    lastForm r f=centreForm := by
  induction r with
  | zero => exact forced_core h
  | succ r ih => exact ih (lower_fit (s:=big) h)

theorem path_tail {r} {f : Sheet (4+r)} {m : Bool}
    (h : Starchaser.Fit f (path r m)) : lastForm r f=sideForm m := by
  induction r with
  | zero => exact forced_wing h
  | succ r ih => exact ih (lower_fit (s:=if m then hi else lo) h)

end Ternary.Feathertail
