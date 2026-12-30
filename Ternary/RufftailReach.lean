import Ternary.RockpigeonSurplus

/-! Separate interior witnesses for a common face. -/
namespace Ternary.Rufftail
open Lower Chart
set_option maxHeartbeats 6080000
set_option maxRecDepth 6086

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly
open Bandbird
open Hihi
open Monarchfly
open Goldenthroat
open Pinkwing
open Silveryeye
open Russetwing
open Bluebird
open Silvercap
open Blackspur
variable {p q : Nat} {r : Frame d k} {Z : List (Sheet d)}
open Hookbill
open Kingquail
open Pygmyowl
variable {T : List (Sheet d)} {P : Window d → Prop}
open Sharpwing
open Bronzewing
open Rockpigeon
open Paintedwing
variable {n : Nat}

/-- A face can reach different templates at different internal words. -/
def Together (r : Frame d k) (w : Window d) (e : Sheet d) (T : List (Sheet d)) :=
  Shadow e w ∧ ∀ f∈T, Reaches r w f

theorem some_symbol (s : Option Side) : ∃ u, allows s u=true := by
  cases s with
  | none => exact ⟨none,rfl⟩
  | some x =>
    have h : ∀ v : Side, ∃ i : Fin 3, allows (some v) (some i)=true := by
      intro v
      cases v <;> rename_i a <;> revert a <;> decide
    obtain ⟨i,p⟩ := h x
    exact ⟨some i,p⟩

theorem locked_reach (r : Frame d k) (u : Cut) (w : Window d) (f : Sheet (d+1)) :
    Reaches (.lock r) (u,w) f ↔ allows f.1 u=true ∧ Reaches r w f.2 := by
  rw [permitted]
  constructor
  · rintro ⟨x,a,b⟩
    exact ⟨a,x,b⟩
  rintro ⟨a,x,b⟩
  exact ⟨x,a,b⟩

theorem moving_reach (r : Frame d k) (u : Cut) (w : Window d) (f : Sheet (d+1)) :
    Reaches (.pass r) (u,w) f ↔ Reaches r w f.2 := by
  constructor
  · rintro ⟨⟨v,x⟩,_,b⟩
    exact ⟨x,b⟩
  rintro ⟨x,b⟩
  obtain ⟨v,a⟩ := some_symbol f.1
  exact ⟨(v,x),(permitted _ _).mp a,b⟩

end Ternary.Rufftail
