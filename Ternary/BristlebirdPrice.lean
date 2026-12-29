import Ternary.RosyfinchForce

/-! Force a leak with arbitrary product and row deletions. -/
namespace Ternary.Bristlebird
open Lower Chart
set_option maxHeartbeats 3630000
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
/-- Payment available to force an incoming row, using either price. -/
def Room (d r m q w : Nat) :=
  let k := d-r
  let b := Treepipit.value r
  let e := Treepipit.extra r
  2^k*(m+2*q)+2*w < b*4^k+e*3^k ∨
  2^k*(m+2*q)+w < (b-1)*4^k+(e+1)*3^k

theorem positive (l : 1≤r) (h : r≤8) : 0<Treepipit.value r := by
  have y : ∀ j : Fin 9, 1≤j.val → 0<Treepipit.value j.val := by decide +kernel
  exact y ⟨r,by omega⟩ l

theorem bounded (s : J.Nodup) : J.length≤d := by
  simpa using s.length_le_of_subset (l₂:=List.finRange d) (fun _ _ => List.mem_finRange _)

theorem exit_row (p : Double A) (n : J.Nodup) (v : J.length=r)
    (l : 1≤r) (h : r≤8) (u : Room d r A.length D.length W.length) :
    ∃ x, Active.count A x=0 ∧ Active.count D x=0 ∧ x∉W ∧
      (∃ j∈J, axis x j=none) ∧ ∀ i∈J, ¬Pressure A i x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r≤d by rw [←v];exact bounded n)
  unfold Room at u
  rw [Nat.add_sub_cancel_left] at u
  exact forcing (Treepipit.valid h) (Treepipit.full h) (positive l h) v n p u

theorem prices_of (p : Double A) (n : J.Nodup) (v : J.length=r)
    (l : 1≤r) (h : r≤8) (y : Leaks A D J W) :
    let k := d-r
    let b := Treepipit.value r
    let e := Treepipit.extra r
    b*4^k+e*3^k≤2^k*(A.length+2*D.length)+2*W.length ∧
    (b-1)*4^k+(e+1)*3^k≤2^k*(A.length+2*D.length)+W.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r≤d by rw [←v];exact bounded n)
  dsimp only
  rw [Nat.add_sub_cancel_left]
  exact prices (Treepipit.valid h) (Treepipit.full h) (positive l h) v n p y

end Ternary.Bristlebird
