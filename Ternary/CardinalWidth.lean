import Ternary.CardinalAssign

/-! A source component on at least eight axes, and nine in dimensions ten and eleven. -/
namespace Ternary.Cardinal
open Lower Chart
set_option maxHeartbeats 3640000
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
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
theorem seven (p : Double A) (t : A.length≤2^d)
    (c : Assigned A [] [] E) (h : Source E J) :
    7<J.length :=
  too_large p c h (by decide) (fun _ l a v => Bristlebird.free v l a t)

theorem more (p : Double A) (t : A.length≤2^d) (y : d=10 ∨ d=11)
    (c : Assigned A [] [] E) (h : Source E J) :
    8<J.length := by
  refine too_large p c h (by decide) ?_
  intro r l a v
  by_cases u : r≤7
  · exact Bristlebird.free v l u t
  rw [show r=8 by omega]
  exact Bristlebird.eight y t (by simp;split <;> decide)

theorem obstruction (p : Double A) (t : A.length≤2^d) (a : 0<d)
    (c : Assigned A [] [] E) :
    ∃ J, Source E J ∧ Malkoha.Links (fun i j => E (J.get i) (J.get j)) ∧
      7<J.length ∧ (d=10 ∨ d=11 → 8<J.length) := by
  obtain ⟨J,h,_,b⟩ := component (initial E a)
  exact ⟨J,h,b,seven p t c h,fun y => more p t y c h⟩

theorem width (p : Double A) (a : 0<d) (h : Malkoha.Width A (fun _ => True) 7) :
    2^d<A.length := by
  apply Nat.lt_of_not_ge
  intro t
  obtain ⟨J,g,b,y,_⟩ := obstruction p t a (all_spokes p [] [])
  exact Nat.not_le_of_gt y (h _ g.used J.get (Malkoha.indices g.diff) (fun _ => trivial) b)

theorem width_eight (p : Double A) (y : d=10 ∨ d=11)
    (h : Malkoha.Width A (fun _ => True) 8) : 2^d<A.length := by
  apply Nat.lt_of_not_ge
  intro t
  obtain ⟨J,g,b,_,z⟩ := obstruction p t (by omega) (all_spokes p [] [])
  exact Nat.not_le_of_gt (z y) (h _ g.used J.get (Malkoha.indices g.diff) (fun _ => trivial) b)

end Ternary.Cardinal
