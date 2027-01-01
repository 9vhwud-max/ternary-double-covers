import Ternary.FreesiaCubeSmall

/-! Two possible off-path omissions need only one bit. -/
namespace Ternary.FreesiaBinary
open Cycle Lift
set_option maxHeartbeats 17330000
set_option maxRecDepth 17336

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
def tag2 (i j : Fin 3) := decide (j=i+1)

def other (i : Fin 3) (p : Bool) := if p then i+2 else i+1

theorem other_safe (i j : Fin 3) (p : Bool) (h : j=i ∨ tag2 i j=p) :
    j≠other i p := by
  exact (by decide : ∀ u v : Fin 3, ∀ b, v=u ∨ tag2 u v=b → v≠other u b) i j p h

def palette := [false,true]

theorem in_palette (b : Bool) : b ∈ palette := by cases b <;> decide

end Ternary.FreesiaBinary
