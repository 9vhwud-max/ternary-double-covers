import Ternary.WhiteeyePacking

/-! Using the letter correction even when the lit floor falls short of the binary target. -/
namespace Ternary.Stork
open Lower Chart
set_option maxHeartbeats 3580000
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
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
open Flyeater
variable {q₀ w₀ w s m a : Nat}
open Thrush
variable {n t : Nat}
open Whiteeye
variable {g : Nat}
theorem earlier (a : 1≤c) (h : 1≤k) :
    Thrush.bill (k+1) 1 q₀ w₀ q w ≤ 4*Thrush.bill k c q₀ w₀ q w := by
  have y (x z : Nat) : Thrush.price (k+1) 1 x z≤2*Thrush.price k c x z := by
    have v := Thrush.up (k:=k) (q:=x) (w:=z) (by decide : 1≤1) a
    unfold Thrush.price at v ⊢
    omega
  have z := Nat.mul_le_mul (show k+1≤2*k by omega) (y q w)
  rw [show 2*k*(2*Thrush.price k c q w)=4*(k*Thrush.price k c q w) by
    rw [show 4=2*2 by decide];ac_rfl] at z
  have f := y q₀ w₀
  unfold Thrush.bill
  omega

theorem nine (p : Double A) (t : A.length≤2^d) (y : d=8+k) (h : 2≤k)
    (f : Low 8 b c) (l : ExactFloor 8 (b+e)) (s : 1≤c)
    (a : 2^8*4^k+g ≤ b*4^k+e*3^k)
    (v : 4*g≤mass1 (k+1)) (z : R 0 0)
    (u : ∀ q w, R q w → Thrush.bill k c D.length W.length q w<g) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=9 ∧ Stair A D W R J := by
  apply Flyeater.select z p
  intro j m
  by_cases i : j<8
  · apply Thrush.dense (k:=k+1) (by omega) (by omega) t _ j i
    intro q w r
    have b := Stork.earlier (q:=q) (w:=w) (q₀:=D.length) (w₀:=W.length) s (by omega : 1≤k)
    have x := u _ _ r
    unfold mass1 at v
    omega
  rw [show j=8 by omega]
  apply Thrush.over y t f l
  intro q w r
  have := u q w r
  omega

end Ternary.Stork
