import Ternary.BarbthroatFloors

/-! A nine-axis component surviving arbitrary row deletions. -/
namespace Ternary.Barbthroat
open Lower Chart
set_option maxHeartbeats 5720000
set_option maxRecDepth 5726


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
open Cardinal
open Whitetail
open Variedwing

theorem deletion (p : Double A) (a : 10≤d) (u : d≤12) (t : A.length≤2^d)
    (c : Assigned A D W E) (h : Source E J) (l : J.length≤8) :
    reserve d≤2^(d-7)*D.length+W.length := by
  obtain ⟨x,y⟩ := robust p a c h l
  rcases (show d=10 ∨ d=11 ∨ d=12 by omega) with rfl|rfl|rfl <;>
    simp [reserve] at x y t ⊢ <;> omega

theorem resilient (p : Double A) (a : 10≤d) (u : d≤12) (t : A.length≤2^d)
    (c : Assigned A D W E) (z : 2^(d-7)*D.length+W.length<reserve d) :
    ∃ J, Source E J ∧ Malkoha.Links (fun i j => E (J.get i) (J.get j)) ∧ 9≤J.length := by
  obtain ⟨J,g,_,b⟩ := component (initial E (by omega))
  refine ⟨J,g,b,?_⟩
  by_cases l : J.length≤8
  · exact False.elim (Nat.not_le_of_gt z (deletion p a u t c g l))
  omega

end Ternary.Barbthroat
