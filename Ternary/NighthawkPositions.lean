import Ternary.NighthawkRotate

/-! Transport the ordered broad-pair count to the leading positions. -/
namespace Ternary.Nighthawk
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

theorem ordered_flag (R : Order d) (C : List (Box d)) (a b : Fin d) :
    flag (C.map (reorder R.read)) a b=flag C (R.read a) (R.read b) := by
  have u : broad (C.map (reorder R.read)) a b ↔ broad C (R.read a) (R.read b) := by
    constructor
    · intro h v s
      obtain ⟨c,m,r,t⟩ := h v s
      obtain ⟨y,g,rfl⟩ := List.mem_map.mp m
      rw [read_at] at r t
      exact ⟨y,g,r,t⟩
    intro h v s
    obtain ⟨c,m,r,t⟩ := h v s
    exact ⟨_,List.mem_map_of_mem m,by rw [read_at];exact r,by rw [read_at];exact t⟩
  unfold flag
  simp only [u]

theorem ordered_number (R : Order d) (a b : Fin d) :
    number (orderGroups R V) a b=number V (R.read a) (R.read b) := by
  simp [number,total,orderGroups,Function.comp_def,ordered_flag]

def exchange (i j x : Fin d) := if x=i then j else if x=j then i else x

theorem undo (i j x : Fin d) : exchange i j (exchange i j x)=x := by
  by_cases a : x=i
  · simp [exchange,a]
  by_cases b : x=j
  · simp [exchange,b]
  simp [exchange,a,b]

def firstTwo (i j : Fin 5) : Order 5 where
  read := fun x => exchange 0 i (exchange 1 (exchange 0 i j) x)
  back := fun x => exchange 1 (exchange 0 i j) (exchange 0 i x)
  left := fun a => by simp only [undo]
  right := fun a => by simp only [undo]

theorem positions : ∀ i j : Fin 5, i≠j →
    (firstTwo i j).read 0=i ∧ (firstTwo i j).read 1=j := by decide +kernel

end Ternary.Nighthawk
