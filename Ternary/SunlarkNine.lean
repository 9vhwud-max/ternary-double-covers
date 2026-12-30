import Ternary.SunlarkWidth

/-! The nine-axis obstruction now includes dimension twelve. -/
namespace Ternary.Sunlark
open Lower Chart
set_option maxHeartbeats 5670000
set_option maxRecDepth 5676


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

theorem margin {d m : Nat} (a : 10≤d) (u : d≤12)
    (z : 247*4^(d-8)+30*3^(d-8)≤2^(d-8)*m) :
    (if d=10 then 1056 else if d=11 then 2078 else 4104)≤m ∧ 2^d<m := by
  rcases (show d=10 ∨ d=11 ∨ d=12 from by omega) with rfl|rfl|rfl <;>
    simp at z ⊢ <;> omega

theorem numerical (p : Double A) (a : 10≤d) (u : d≤12)
    (h : Malkoha.Width A (fun _ => True) 8) :
    (if d=10 then 1056 else if d=11 then 2078 else 4104)≤A.length :=
  (margin a u (bounded_width p a h)).1

theorem nine (p : Double A) (a : 10≤d) (u : d≤12) (t : A.length≤2^d)
    (c : Assigned A [] [] E) (h : Source E J) : 9≤J.length := by
  by_cases e : J.length≤8
  · have z := (margin a u (source_eight p a c h e)).2
    simp at z
    omega
  omega

theorem component_nine (p : Double A) (a : 10≤d) (u : d≤12)
    (t : A.length≤2^d) (c : Assigned A [] [] E) :
    ∃ J, Source E J ∧ Malkoha.Links (fun i j => E (J.get i) (J.get j)) ∧ 9≤J.length := by
  obtain ⟨J,h,_,b⟩ := component (initial E (by omega))
  exact ⟨J,h,b,nine p a u t c h⟩

end Ternary.Sunlark
