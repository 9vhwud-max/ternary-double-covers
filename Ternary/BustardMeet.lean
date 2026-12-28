import Ternary.BustardGlow

/-! The common point lemma in every dimension. -/
namespace Ternary.Bustard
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
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

/-- A common template makes disjoint nonzero low bits impossible. -/
theorem joint_point (h : Panel A) (p : P ⊆ A) (q : Q ⊆ A)
    (n : Glows P) (m : Glows Q) :
    ∃ x : Point d, firstBit P (Nene.here x)=1 ∧ firstBit Q (Nene.here x)=1 := by
  induction d with
  | zero =>
    obtain ⟨⟨⟩,x⟩ := n;obtain ⟨⟨⟩,y⟩ := m
    exact ⟨(),x,y⟩
  | succ d ih =>
    obtain ⟨v,r,t⟩ : ∃ v, Glows (crop (some v) P) ∧ Glows (crop (some v) Q) := by
      rcases fork h with k|⟨a,k⟩
      · exact meet_letter (fun b u => k b (p u)) n (fun b u => k b (q u)) m
      exact ⟨a,fixed_letter (fun b u => k b (p u)) n,fixed_letter (fun b u => k b (q u)) m⟩
    have sub (D : List (Box (d+1))) (k : D ⊆ A) : crop (some v) D ⊆ Row A := by
      intro b u
      obtain ⟨c,w,rfl⟩ := List.mem_map.mp (crop_row _ _ u)
      exact List.mem_map_of_mem (k w)
    obtain ⟨x,e,f⟩ := ih (panel_sub h (fun _ u => u)) (sub _ p) (sub _ q) r t
    exact ⟨(v,x),(on_cut _ _ _).trans e,(on_cut _ _ _).trans f⟩

end Ternary.Bustard
