import Ternary.RosyfinchWalk

/-! Two bounds for a star in the block with all pressures outside it. -/
namespace Ternary.Rosyfinch
open Lower Chart
set_option maxHeartbeats 3620000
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
variable {E F : List (Box (r+k))} {I : List (Fin (r+k))} {Z : List (Window (r+k))}

theorem prices (f : StarFloor r b) (a : ExactFloor r (b+e)) (v : 0<b)
    (m : I.length=r) (n : I.Nodup) (p : Double E) (t : Leaks E F I Z) :
    b*4^k+e*3^k ≤ 2^k*(E.length+2*F.length)+2*Z.length ∧
    (b-1)*4^k+(e+1)*3^k ≤ 2^k*(E.length+2*F.length)+Z.length := by
  have y : ExactFloor r (b-1+(e+1)) := by rw [show b-1+(e+1)=b+e by omega];exact a
  have z := exact_bound (coupled f) y m n p t
  rw [Charge,Nat.one_mul] at z
  exact ⟨exact_bound (direct f) a m n p t,z⟩

theorem forcing (f : StarFloor r b) (a : ExactFloor r (b+e)) (v : 0<b)
    (m : I.length=r) (n : I.Nodup) (p : Double E)
    (u : 2^k*(E.length+2*F.length)+2*Z.length < b*4^k+e*3^k ∨
         2^k*(E.length+2*F.length)+Z.length < (b-1)*4^k+(e+1)*3^k) :
    ∃ x, Active.count E x=0 ∧ Active.count F x=0 ∧ x ∉ Z ∧
      (∃ j ∈ I, axis x j=none) ∧
      ∀ i ∈ I, ¬Pressure E i x := by
  apply Classical.byContradiction
  intro b
  have t : Leaks E F I Z := fun x z y g o =>
    Classical.byContradiction (fun l => b ⟨x,z,y,l,g,o⟩)
  have := prices f a v m n p t
  omega

end Ternary.Rosyfinch
