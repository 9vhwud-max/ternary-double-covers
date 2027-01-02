import Ternary.OleariaEmptyAverage

/-! If one test is never universal then it cannot double the mass. -/
namespace Ternary.OleariaRate
open Cycle Lift
set_option maxHeartbeats 21560000
set_option maxRecDepth 21566

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter OleariaHold OleariaPins OleariaMinimal OleariaTrigger
open OleariaLimit OleariaSkip OleariaExtend OleariaRemaining
variable {f g : List (α → Bool) → Nat}
open OleariaFace OleariaCube OleariaOut OleariaIn
open OleariaShare
open OleariaLayer
open OleariaTop
open OleariaZero
open OleariaLocal
open OleariaLedger
open OleariaBalance
open OleariaMeasure
open OleariaEmpty
theorem single (h : X.length≤u) (e : ∃ x∈X, p x=false) :
    bill X [p]<2*u := by
  obtain ⟨x,v,t⟩ := e
  have y := (List.filter_append_perm p X).length_eq
  rw [List.length_append] at y
  have z : x∈X.filter (fun a => !p a) := List.mem_filter.mpr ⟨v,by simp [t]⟩
  have q := List.length_pos_of_mem z
  rw [next,zero]
  omega

end Ternary.OleariaRate
