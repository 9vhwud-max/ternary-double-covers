import Ternary.WoodshrikeBridge

/-! A partition of a shared union obtained from only one of its completions. -/
namespace Ternary.Woodshrike
open Lower Chart
set_option maxHeartbeats 4890000
set_option maxRecDepth 4896

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch

variable {D N : List (Box d)}

theorem share (h : CometCore.Twice ((C++D)++A)) (u : Longclaw.Partition C N) :
    ∃ V : List (Box d), V.length=N.length+CometInd.edges D+bridge D A ∧
      Longclaw.Partition (C++D) V := by
  obtain ⟨Y,j,v⟩ := edge_cells D
  obtain ⟨Z,k,w⟩ := bridge_cells D A
  refine ⟨N++Y++Z,by rw [List.length_append,List.length_append,j,k],?_⟩
  intro p
  have a := h p
  rw [split_tally,split_tally] at a
  rw [split_tally,split_tally,split_tally,w]
  have b := u p
  have c := v p
  rcases (show tally D p=0 ∨ tally D p=1 ∨ tally D p=2 by omega) with e|e|e <;>
    rw [e] at c ⊢ <;> omega

def pairs (n : Nat) := (n*n-n)/2

theorem edges_le_pairs (A : List (Box d)) : CometInd.edges A≤pairs A.length := by
  have := (EmberLift.tight A).1
  unfold pairs
  omega

theorem first (h : CometCore.Twice (C++A)) (i : 0<C.length) :
    ∃ V : List (Box d), V.length≤1+pairs (C.length-1)+(C.length-1)*A.length ∧
      Longclaw.Partition C V := by
  match C with
  | [] => simp at i
  | b::D =>
    have p : Longclaw.Partition [b] [b] := by
      intro x
      change hit b x+0=0 ∧ hit b x+0=0 ∨ 0<hit b x+0 ∧ hit b x+0=1
      have := hit_small b x
      omega
    obtain ⟨V,l,v⟩ := share (C:=[b]) (D:=D) h p
    have g := bridge_le D A
    have j := edges_le_pairs D
    refine ⟨V,?_,v⟩
    simp only [List.length_cons,List.length_nil] at l ⊢
    simp only [Nat.add_sub_cancel]
    omega

end Ternary.Woodshrike
