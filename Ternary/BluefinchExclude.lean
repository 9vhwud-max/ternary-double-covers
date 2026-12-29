import Ternary.BluefinchLeaves

/-! Two sharp deletion prices even at odd effective product fees. -/
namespace Ternary.Bluefinch
open Lower Chart
set_option maxHeartbeats 3670000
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
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
open Longspur
/-- The effective product price can now be odd. -/
def Cash (d r m q w : Nat) := Room d r (m+q) 0 w

instance (d r m q w : Nat) : Decidable (Cash d r m q w) := by unfold Cash;infer_instance

theorem smaller (y : m≤s) (a : q≤t) (z : w≤v) (u : Cash d r s t v) :
    Cash d r m q w :=
  widen (Nat.add_le_add y a) (Nat.le_refl _) z u

theorem excludes (p : Double A) (n : J.Nodup) (v : J.length=r) (l : 1≤r)
    (b : r≤8) (h : Guard J P q) (t : Protected A J W P) :
    ¬Cash d r A.length q W.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r≤d by rw [←v];exact bounded n)
  have g := exact_price (direct (Treepipit.valid b)) (Treepipit.full b) v n p h t
  have y : ExactFloor r (Treepipit.value r-1+(Treepipit.extra r+1)) := by
    have := positive l b
    rw [show Treepipit.value r-1+(Treepipit.extra r+1)=Treepipit.value r+Treepipit.extra r by omega]
    exact Treepipit.full b
  have z := exact_price (coupled (Treepipit.valid b)) y v n p h t
  simp only [Cash,Room,Price,Nat.add_sub_cancel_left,Nat.mul_zero,Nat.add_zero,Nat.one_mul] at g z ⊢
  omega

end Ternary.Bluefinch
