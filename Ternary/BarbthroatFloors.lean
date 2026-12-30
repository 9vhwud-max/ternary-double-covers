import Ternary.VariedwingRobust

/-! New quantitative lower bounds at pressure width eight. -/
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

def minimum (d : Nat) := if d=10 then 1058 else if d=11 then 2082 else 4115

def reserve (d : Nat) := if d=10 then 126 else if d=11 then 234 else 151

theorem numerical (p : Double A) (a : 10≤d) (u : d≤12)
    (c : Assigned A D [] E) (h : Source E J) (l : J.length≤8) :
    minimum d≤A.length+2*D.length := by
  have z := (robust p a c h l).1
  rcases (show d=10 ∨ d=11 ∨ d=12 by omega) with rfl|rfl|rfl <;>
    simp [minimum] at z ⊢ <;> omega

theorem pressure_floor (p : Double A) (a : 10≤d) (u : d≤12)
    (h : Malkoha.Width A (fun _ => True) 8) :
    minimum d≤A.length := by
  obtain ⟨J,g,_,b⟩ := component (initial (Spoke A) (by omega))
  have l := h _ g.used J.get (Malkoha.indices g.diff) (fun _ => trivial) b
  simpa using numerical p a u (all_spokes p [] []) g l

end Ternary.Barbthroat
