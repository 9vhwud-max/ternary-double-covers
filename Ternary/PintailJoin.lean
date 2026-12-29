import Ternary.GoosanderTable

/-! Choosing a new column against all subsequent deletions at once. -/
namespace Ternary.Pintail
open Lower Chart
set_option maxHeartbeats 3510000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
/-- A row on a column, surviving D and avoiding every earlier column. -/
def NewRow (A D : List (Box d)) (J : List (Fin d)) (i : Fin d) (x : Window d) :=
  Pressure A i x ∧ Active.count D x=0 ∧ ∀ j ∈ J, ¬Pressure A j x

def Stays (A D : List (Box d)) (J : List (Fin d)) (q : Nat) (i : Fin d) :=
  ∀ Q : List (Box d), Q.length≤q → ∃ x, NewRow A D J i x ∧ Active.count Q x=0

theorem fresh (t : Stays A D J q i) : i ∉ J := by
  obtain ⟨_,⟨p,_,b⟩,_⟩ := t [] (Nat.zero_le _)
  exact fun m => b i m p

theorem join (K : List (Fin d)) (a : ∀ i∈K, ¬Stays A D J q i) :
    ∃ Q : List (Box d), Q.length≤K.length*q ∧
      ∀ i∈K, ∀ x, NewRow A D J i x → 0<Active.count Q x := by
  induction K with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i K ih =>
    have e : ∃ B : List (Box d), B.length≤q ∧
        ∀ x, NewRow A D J i x → 0<Active.count B x := by
      apply Classical.byContradiction
      intro u
      apply a i List.mem_cons_self
      intro B c
      apply Classical.byContradiction
      intro b
      exact u ⟨B,c,fun x z => Nat.pos_of_ne_zero (fun r => b ⟨x,z,r⟩)⟩
    obtain ⟨B,b,v⟩ := e
    obtain ⟨Q,c,w⟩ := ih (fun k h => a k (List.mem_cons_of_mem _ h))
    refine ⟨B++Q,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul];omega
    intro k m x g
    rw [Stilts.append]
    rcases List.mem_cons.mp m with rfl|h
    · have := v x g;omega
    have := w _ h x g
    omega

end Ternary.Pintail
