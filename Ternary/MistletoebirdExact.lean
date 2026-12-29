import Ternary.MistletoebirdEven

/-! The all-letter branches retain the stronger floor of an actual double cover. -/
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
def ExactFloor (r t : Nat) := ∀ A : List (Box r), Double A → t≤A.length

variable {E F : List (Box (r+k))} {I : List (Fin (r+k))} {Z : List (Window (r+k))}

theorem double_walk (f : Low r b c) (a : ExactFloor r (b+e))
    (n : I.length≤r) (p : Double E) (t : Blocked E F I Z) :
    Charge b e c k E.length F.length Z.length := by
  induction k with
  | zero =>
    have u := a _ p
    simp only [Charge,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    omega
  | succ k ih =>
    obtain ⟨j,K,rfl⟩ := missing (d:=r+k) (J:=I) (by omega)
    rw [List.length_map] at n
    have y (v : Fin 3) := ih n (restrict_double p j v) (localize t (some v))
    have s := even_walk f n (take_even (of_double p).balanced j none) (localize t none)
    exact Mistletoebird.add _ _ _ (Hawkfinch.balance E j)
      (Hawkfinch.balance F j) (rows_sum Z j) y s

end Ternary.Mistletoebird
