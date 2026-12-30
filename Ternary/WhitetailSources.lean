import Ternary.ChattybirdTable
import Ternary.CardinalWidth

/-! Revised prices for a source after both kinds of deletion. -/
namespace Ternary.Whitetail
open Lower Chart
set_option maxHeartbeats 5660000
set_option maxRecDepth 5666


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

theorem source_prices (p : Double A) (c : Assigned A D W E) (h : Source E J)
    (v : J.length=r) (l : 1≤r) (a : r≤8) :
    let k := d-r
    let b := Chattybird.base r
    let e := Chattybird.bonus r
    b*4^k+e*3^k≤2^k*(A.length+2*D.length)+2*W.length ∧
    (b-1)*4^k+(e+1)*3^k≤2^k*(A.length+2*D.length)+W.length := by
  have g : 0<Chattybird.base r :=
    (by decide +kernel : ∀ i : Fin 9, 1≤i.val → 0<Chattybird.base i.val) ⟨r,by omega⟩ l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r≤d by rw [←v];exact bounded h.diff)
  dsimp only
  rw [Nat.add_sub_cancel_left]
  exact prices (Chattybird.valid a) (Chattybird.full a) g v h.diff p (sealed c h)

theorem seven_rate (p : Double A) (c : Assigned A D [] E) (h : Source E J)
    (v : J.length=r) (l : 2≤r) (a : r≤7) :
    133*2^d≤128*(A.length+2*D.length) := by
  have u := (source_prices p c h v (by omega) (by omega)).1
  have z := Nat.mul_le_mul_right (4^(d-r)) (Chattybird.ratio l a)
  have e : r+(d-r)=d := by have := bounded h.diff;omega
  have y : 2^(d-r)*2^d=2^r*4^(d-r) := by simpa only [e] using Thrush.binary r (d-r)
  rw [Nat.mul_assoc,←y,Nat.mul_assoc] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (d-r))
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^(d-r)) 128]
  simp only [List.length_nil] at u
  omega

end Ternary.Whitetail
