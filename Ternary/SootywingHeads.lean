import Ternary.SootywingTiles

/-! The three four-coordinate groups fit their designated templates. -/
namespace Ternary.Sootywing
open Lower Chart
set_option maxHeartbeats 6120000
set_option maxRecDepth 6126

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open Ravenhawk Fairyfly Bandbird Hihi Monarchfly Goldenthroat Pinkwing Silveryeye Russetwing
open Silvercap Blackspur Sharpwing Rockpigeon Paintedwing Rufftail
open scoped Classical
variable {d k j r : Nat} {e f : Sheet d} {A D M : List (Box d)} {V W : List (List (Box d))}
  {Z Y : List (Sheet d)} {w : Window d} {b : Box d} {x : Point d} {mode : Bool}

def centreForm : Sheet 4 := (none,none,none,none,())
def sideForm (mode : Bool) : Sheet 4 :=
  if mode then (some (.one 0),some (.one 0),none,none,())
  else (none,none,some (.one 0),some (.one 0),())

theorem core_twice : Twice core6 := by
  rintro ⟨a,b,c,d,⟨⟩⟩
  revert a b c d
  decide +kernel

theorem arm_twice (mode : Bool) : Twice (arm mode) := by
  rintro ⟨a,b,c,d,⟨⟩⟩
  revert mode a b c d
  decide +kernel

theorem core_fit : Starchaser.Fit centreForm core6 := by
  intro b h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  obtain rfl := List.mem_singleton.mp h
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem arm_fit (mode : Bool) : Starchaser.Fit (sideForm mode) (arm mode) := by
  intro b h
  cases mode
  ·
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  ·
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩

end Ternary.Sootywing
