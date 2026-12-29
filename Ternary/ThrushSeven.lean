import Ternary.ThrushEarlier

/-! The two corrected seven-column prices each suffice to reach eight pivots. -/
namespace Ternary.Thrush
open Lower Chart
set_option maxHeartbeats 3560000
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
theorem seven_lit : Floor 7 133 := fun _ => Goosander.seven

theorem seven_exact : ExactFloor 7 148 := fun _ => Darter.size7

theorem dense (y : d=7+k) (n : 3≤k) (t : m≤2^d)
    (g : ∀ q w, R q w → bill k 1 q₀ w₀ q w < 4*4^k+16*3^k) :
    ∀ j<8, Fits d m q₀ w₀ j R := by
  intro j h
  by_cases z : j<7
  · exact small y n t (by decide : 1≤1)
      (fun q w a => Nat.lt_of_lt_of_le (g q w a) (factor n).1) z
  rw [show j=7 by omega]
  exact top (e:=16) y t (paired seven_lit) seven_exact (by decide) g

theorem strong (y : d=7+k) (n : 3≤k) (t : m≤2^d)
    (g : ∀ q w, R q w → bill k 2 q₀ w₀ q w < 5*4^k+15*3^k) :
    ∀ j<8, Fits d m q₀ w₀ j R := by
  intro j h
  by_cases z : j<7
  · exact small y n t (by decide : 1≤2)
      (fun q w a => Nat.lt_of_lt_of_le (g q w a) (factor n).2) z
  rw [show j=7 by omega]
  exact top (e:=15) y t (single seven_lit) seven_exact (by decide) g

theorem over (y : d=r+k) (t : m≤2^d) (f : Low r b c) (l : ExactFloor r (b+e))
    (g : ∀ q w, R q w → 2^r*4^k+bill k c q₀ w₀ q w < b*4^k+e*3^k) :
    Fits d m q₀ w₀ r R := by
  refine ⟨b,e,c,f,l,?_⟩
  intro q w v
  have z := Nat.mul_le_mul_left (2^k) t
  rw [y,binary] at z
  have a := g q w v
  unfold bill price at a
  rw [show d-r=k by omega,Nat.mul_add (2^k),←Nat.mul_assoc (2^k) 2]
  omega

end Ternary.Thrush
