import Ternary.MistletoebirdExact

/-! Two simultaneous bounds for arbitrary mixtures of deleting boxes and individual rows. -/
namespace Ternary.Mistletoebird
open Lower Chart
set_option maxHeartbeats 3540000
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
variable {E F : List (Box (r+k))} {I : List (Fin (r+k))} {Z : List (Window (r+k))}

theorem both (f : Floor r b) (a : ExactFloor r (b+e)) (v : 0<b)
    (n : I.length≤r) (p : Double E) (t : Blocked E F I Z) :
    b*4^k+e*3^k ≤ 2^k*(E.length+2*F.length)+2*Z.length ∧
    (b-1)*4^k+(e+1)*3^k ≤ 2^k*(E.length+2*F.length)+Z.length := by
  have y : ExactFloor r (b-1+(e+1)) := by rw [show b-1+(e+1)=b+e by omega];exact a
  have z := double_walk (paired f) y n p t
  rw [Charge,Nat.one_mul] at z
  exact ⟨double_walk (single f) a n p t,z⟩

theorem missed_rows (f : Floor r b) (a : ExactFloor r (b+e)) (v : 0<b)
    (n : I.length≤r) (p : Double E)
    (u : 2^k*(E.length+2*F.length)+2*Z.length < b*4^k+e*3^k ∨
         2^k*(E.length+2*F.length)+Z.length < (b-1)*4^k+(e+1)*3^k) :
    ∃ x, Active.count E x=0 ∧ Active.count F x=0 ∧ x ∉ Z ∧
      ∀ i ∈ I, ¬Pressure E i x := by
  apply Classical.byContradiction
  intro b
  have t : Blocked E F I Z := fun x z y m =>
    Classical.byContradiction (fun l => b ⟨x,z,y,l,m⟩)
  have := both f a v n p t
  omega

end Ternary.Mistletoebird
