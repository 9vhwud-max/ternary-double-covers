import Ternary.MistletoebirdPrice

/-! Two arbitrary deletion resources at each unmarked test. -/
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
/-- Literal floors on the residual lists, including arbitrary exceptions. -/
def Low (r b c : Nat) :=
  ∀ (A D : List (Box r)) (J : List (Fin r)) (W : List (Window r)),
    FlareCut.Balanced A → Blocked A D J W →
      b≤A.length+2*D.length+c*W.length

theorem single (h : Floor r b) : Low r b 2 :=
  fun _ _ _ _ p t => (Hornedowl.base h p t).1

theorem paired (h : Floor r b) : Low r (b-1) 1 := by
  intro A D J W p t
  have y := (Hornedowl.base h p t).2
  omega

variable {E F : List (Box (r+k))} {I : List (Fin (r+k))} {Z : List (Window (r+k))}

theorem even_walk (f : Low r b c) (n : I.length≤r)
    (p : FlareCut.Balanced E) (t : Blocked E F I Z) :
    Charge b 0 c k E.length F.length Z.length := by
  induction k with
  | zero =>
    simpa only [Charge,Nat.pow_zero,Nat.zero_mul,Nat.mul_one,Nat.add_zero,Nat.one_mul]
      using f _ _ _ _ p t
  | succ k ih =>
    obtain ⟨j,K,rfl⟩ := missing (d:=r+k) (J:=I) (by omega)
    rw [List.length_map] at n
    have y (u : Cut) := ih n (take_even p j u) (localize t u)
    exact Mistletoebird.add _ _ _ (Hawkfinch.balance E j)
      (Hawkfinch.balance F j) (rows_sum Z j) (fun v => y (some v)) (y none)

end Ternary.Mistletoebird
