import Ternary.MountainwrenEdges

/-! Finite paths on a specified list and the symmetry of the strict trade graph. -/
namespace Ternary.Helmetbill
open Lower Chart
set_option maxHeartbeats 5240000
set_option maxRecDepth 5246

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot
open Flyrobin
open Pettybird
open Mountainwren

variable {β : Type} {B : List β} {E : β → β → Prop} {s c : β}

/-- Reachability by a finite walk using only listed vertices. -/
inductive Walk (B : List β) (E : β → β → Prop) (s : β) : β → Prop
  | stay : s ∈ B → Walk B E s s
  | step {u t : β} : Walk B E s u → t ∈ B → E u t → Walk B E s t

theorem start_mem (g : Walk B E s c) : s ∈ B := by
  induction g with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem end_mem (g : Walk B E s c) : c ∈ B := by
  cases g with
  | stay h => exact h
  | step _ h _ => exact h

theorem concatenate {u : β} (g : Walk B E s c) (h : Walk B E c u) :
    Walk B E s u := by
  induction h with
  | stay _ => exact g
  | step _ h e ih => exact .step ih h e

theorem backwards (hs : ∀ a b, E a b → E b a) (g : Walk B E s c) :
    Walk B E c s := by
  induction g with
  | stay h => exact .stay h
  | step g h e ih =>
    exact concatenate (.step (.stay h) (end_mem g) (hs _ _ e)) ih

theorem alt_edge (L : List (Item d)) (i : Fin d) (v w : Fin 3)
    (c u : Tail i) (h : Edge L i v w c u) : Edge L i v w u c := by
  obtain ⟨⟨p,hc,hu⟩,he⟩ := h
  refine ⟨⟨p,hu,hc⟩,?_⟩
  unfold Opp at *
  omega

end Ternary.Helmetbill
