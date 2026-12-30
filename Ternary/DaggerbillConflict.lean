import Ternary.AshwingRobust

/-! A persistent pair of overlapping shadows with incomparable pricing requirements. -/
namespace Ternary.Daggerbill
open Lower Chart
set_option maxHeartbeats 6230000
set_option maxRecDepth 6236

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
open Feathertail
open Forestking
open Ashwing

theorem first_choice {s : Side} {f : Sheet (d+1)} (a : Starchaser.Fit f (placeAll s A))
    (h : A≠[]) : f.1=none ∨ f.1=some s := by
  obtain ⟨b,v⟩ := List.exists_mem_of_ne_nil A h
  cases e : f.1 with
  | none => exact .inl rfl
  | some t =>
    have j : s=t := (obeys_of_match (a (placeBox s b) (List.mem_map_of_mem v))).1 t e
    exact .inr (congrArg some j.symm)

def Conflict (e f : Sheet d) := touches e f=true ∧ sameFree e f=false ∧
  Lancebill.sameOn e e f=false ∧ encloses f e=false

theorem extend_conflict {e f : Sheet (d+1)} (a : Conflict e.2 f.2)
    (z : shared e.1 f.1=true) : Conflict e f := by
  obtain ⟨u,v,j,k⟩ := a
  unfold Conflict
  rw [touches,sameFree,Lancebill.sameOn,encloses,u,v,j,k,z]
  simp

theorem leading {m : Bool} {e f : Option Side}
    (a : e=none ∨ e=some big) (b : f=none ∨ f=some (if m then hi else lo)) :
    shared e f=true := by
  cases m <;> rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rfl

end Ternary.Daggerbill
