import Ternary.HornedowlSplit

/-! Adding three exact-letter budgets and an even star budget. -/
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
/-- b is the base term, e the improvement on an all-letter branch,
and c is the price of one isolated exceptional row. -/
def Charge (b e c k m q w : Nat) := b*4^k+e*3^k ≤ 2^k*(m+2*q)+c*w

theorem add (m q w : Cut → Nat) {a n z : Nat}
    (ma : Greylag.four m=2*a) (qa : Greylag.four q=2*n) (wa : Greylag.four w=z)
    (l : ∀ v : Fin 3, Charge b e c k (m (some v)) (q (some v)) (w (some v)))
    (s : Charge b 0 c k (m none) (q none) (w none)) :
    Charge b e c (k+1) a n z := by
  have m' := congrArg (fun v => 2^k*v) ma
  have q' := congrArg (fun v => 2^k*(2*v)) qa
  have w' := congrArg (fun v => c*v) wa
  have l0 := l 0
  have l1 := l 1
  have l2 := l 2
  simp only [Charge,Greylag.four,Nat.mul_add,Nat.zero_mul] at m' q' w' l0 l1 l2 s ⊢
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,
    ←Nat.mul_assoc b,←Nat.mul_assoc e,Nat.mul_assoc (2^k) 2 a,
    Nat.mul_assoc (2^k) 2 (2*n)]
  omega

end Ternary.Mistletoebird
