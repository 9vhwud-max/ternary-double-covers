import Ternary.BabblerCross

/-! Swap the first two coordinates and keep point separation. -/
namespace Ternary.Babbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

def turn (w : Word α 5) : Word α 5 := (w.2.1,w.1,w.2.2)
def mirror (f : Signal 5) : Signal 5 := fun w => f (turn w)
def twin (f : Signal 5) : Signal 3 := cut (cut f none) none

theorem mirror_back (f : Signal 5) : mirror (mirror f)=f := rfl
theorem twin_turn (f : Signal 5) : twin (mirror f)=twin f := rfl

theorem turn_volume (b : Box 5) (w : Window 5) : vol w (turn b)=vol (turn w) b := by
  change overlap w.1 b.2.1*(overlap w.2.1 b.1*vol w.2.2 b.2.2)=
    overlap w.2.1 b.1*(overlap w.1 b.2.1*vol w.2.2 b.2.2)
  ac_rfl

theorem turn_bit (C : List (Box 5)) : mirror (bit C)=bit (C.map turn) := by
  funext w
  simp [mirror,bit,total,Function.comp_def,turn_volume]

theorem mirror_strong {f : Signal 5} (h : Strong f) : Strong (mirror f) := by
  obtain ⟨C,p,t,rfl⟩ := h
  have s : (turn (α:=Side))=reorder (firstTwo 1 0).read := rfl
  refine ⟨C.map turn,?_,?_,turn_bit C⟩
  · rw [s]
    exact ordered_panels (firstTwo 1 0) (V:=[C]) (by simpa using p) _ List.mem_cons_self
  intro x
  rw [s,same_tally]
  exact t _

theorem mirror_start {v : α → Signal 5} (h : Start S v) :
    Start S (fun a => mirror (v a)) :=
  ⟨fun a m => mirror_strong (h.1 a m),fun x => h.2 (turn x)⟩

theorem mirror_cover {v : α → Signal 5} {P : List (Box 5)} (h : Covered S v P) :
    Covered S (fun a => mirror (v a)) (P.map turn) := by
  intro w
  have p : total (P.map turn) (mark w)=total P (mark (turn w)) := by
    simp [total,Function.comp_def,mark,turn_volume];rfl
  rw [p];exact h (turn w)

end Ternary.Babbler
