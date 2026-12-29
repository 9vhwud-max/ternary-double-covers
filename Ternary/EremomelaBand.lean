import Ternary.EremomelaRows

/-! Columns with zero, thirty or thirty-two ordered disagreements leave a gap at 112 to 119. -/
namespace Ternary.Eremomela
open Lower Chart
set_option maxHeartbeats 4950000
set_option maxRecDepth 4956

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
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}
open Brushfinch
open Helmetshrike Saltator Redhead Turnstone Weka
open Cisticola Forktail Stoneturner Frogmouth
open Active.Refine SupportCode Beacon Scaup
open Active.Refine.Foot.Offset.Carrier
open Mangotree Coppersmith Crestedlark
open Bronzemannikin

def columnSum (A : List (Box d)) (i : Fin d) :=
  total A (fun b => total A (fun c => Stoneturner.drop (axis b i) (axis c i)))

theorem map_pairs {α β : Type} (L : List α) (f : α → β) (v : β → β → Nat) :
    total (L.map f) (fun b => total (L.map f) (v b))=
      total L (fun b => total L (fun c => v (f b) (f c))) := by
  simp [total,Function.comp_def]

theorem sum_split (G : List (Box (d+1))) :
    distanceSum G=columnSum G 0 + distanceSum (G.map (fun b => b.2)) := by
  unfold distanceSum columnSum
  rw [map_pairs,←total_plus]
  apply Sittella.sum_eq
  intro b _
  rw [←total_plus]
  apply Sittella.sum_eq
  intro c _
  rfl

theorem shift_tail (G : List (Box (d+1))) (j : Fin d) :
    columnSum (G.map (fun b => b.2)) j=columnSum G j.succ := by
  unfold columnSum
  rw [map_pairs]
  rfl

theorem shift_front (G : List (Box (d+1))) (i : Fin (d+1)) :
    columnSum (G.map (raiseAt i)) 0=columnSum G i := by
  unfold columnSum
  rw [map_pairs]
  rfl

theorem band (w : ∀ i, columnSum A i=0 ∨ columnSum A i=30 ∨ columnSum A i=32) :
    ∃ n : Nat, 30*n≤distanceSum A ∧ distanceSum A≤32*n := by
  induction d with
  | zero =>
    have e : distanceSum A=0 := by
      unfold distanceSum
      have t (b : Box 0) : total A (Saltator.depth b)=0 := by
        rw [Sittella.sum_eq (g:=fun _ => 0) (by intro c _;rfl),total_const,Nat.zero_mul]
      rw [Sittella.sum_eq (fun b _ => t b),total_const,Nat.zero_mul]
    exact ⟨0,by omega,by omega⟩
  | succ d ih =>
    obtain ⟨n,x,y⟩ := ih (A:=A.map (fun b => b.2)) (by
      intro i
      rw [shift_tail]
      exact w i.succ)
    rw [sum_split]
    rcases w 0 with e|e
    · exact ⟨n,by omega,by omega⟩
    exact ⟨n+1,by omega,by omega⟩

end Ternary.Eremomela
