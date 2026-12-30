import Ternary.VariedwingPowers

/-! Both deletion prices for an arbitrary source of order at most eight. -/
namespace Ternary.Variedwing
open Lower Chart
set_option maxHeartbeats 5710000
set_option maxRecDepth 5716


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

theorem cheap_small (p : Double A) (a : 10≤d)
    (c : Assigned A D W E) (h : Source E J) (l : J.length≤7) :
    let k := d-8
    248*4^k+29*3^k≤2^k*(A.length+2*D.length)+W.length := by
  dsimp only
  have b := h.used
  have z := (source_prices p c h rfl b (by omega)).1
  have g := compare_small (by omega : 2≤d-8) b l
  rw [show d-8+(8-J.length)=d-J.length by omega] at g
  have t := Nat.le_trans g z
  have y : 2^(d-J.length)=2^(8-J.length)*2^(d-8) := by
    rw [← Nat.pow_add,show 8-J.length+(d-8)=d-J.length by omega]
  rw [y,Nat.mul_assoc] at t
  have m := Nat.mul_le_mul_right W.length
    (Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 1≤8-J.length))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (8-J.length))
  rw [Nat.mul_add _ _ W.length]
  exact Nat.le_trans t (Nat.add_le_add_left m _)

theorem robust (p : Double A) (a : 10≤d) (c : Assigned A D W E)
    (h : Source E J) (l : J.length≤8) :
    let k := d-8
    248*4^k+29*3^k≤2^k*(A.length+2*D.length)+2*W.length ∧
    247*4^k+30*3^k≤2^k*(A.length+2*D.length)+W.length := by
  dsimp only
  by_cases v : J.length=8
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8≤d)
    rw [Nat.add_sub_cancel_left]
    exact prices (b:=248) (e:=29) (fun _ => Ridgetail.eight)
      (Treepipit.full (r:=8) (by decide)) (by decide) v h.diff p (sealed c h)
  have u := cheap_small p a c h (by omega)
  have := Nat.pow_le_pow_left (by decide : 3≤4) (d-8)
  omega

end Ternary.Variedwing
