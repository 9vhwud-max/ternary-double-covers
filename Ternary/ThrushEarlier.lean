import Ternary.ThrushTransfer

/-! All strictly earlier steps have room even without using their letter premiums. -/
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
theorem small (y : d=7+k) (n : 3≤k) (t : m≤2^d) (l : 1≤c)
    (g : ∀ q w, R q w → bill k c q₀ w₀ q w < 12*4^k)
    (z : r<7) : Fits d m q₀ w₀ r R := by
  have f := Goosander.valid r (by omega)
  have u := Goosander.strict r (by omega)
  refine ⟨Goosander.value r,0,2,single f,fun A h => f A (of_double h),?_⟩
  intro q w v
  have b := transfer n (r:=r) (s:=7-r) (by omega) (by omega) l (g _ _ v)
  rw [show k+(7-r)=d-r by omega] at b
  exact estimate (r:=r) (by rwa [show r+(d-r)=d by omega])
    (Nat.le_of_lt u) (by simpa using b)

theorem top (y : d=r+k) (t : m≤2^d) (f : Low r b c) (l : ExactFloor r (b+e))
    (z : 2^r≤b) (g : ∀ q w, R q w → bill k c q₀ w₀ q w < (b-2^r)*4^k+e*3^k) :
    Fits d m q₀ w₀ r R := by
  refine ⟨b,e,c,f,l,?_⟩
  intro q w v
  rw [show d-r=k by omega]
  exact estimate (by rwa [←y]) z (g q w v)

theorem discount (n : 3≤k) : 64*3^k≤27*4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases y : k<3
    · rw [show k=2 by omega];decide
    have := ih (by omega)
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc 27]
    omega

theorem factor (n : 3≤k) :
    4*4^k+16*3^k≤12*4^k ∧ 5*4^k+15*3^k≤12*4^k := by
  have := discount n
  omega

end Ternary.Thrush
