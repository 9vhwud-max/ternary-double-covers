import Ternary.BluefinchLocal

/-! The repair price accepts a subadditive branching charge. -/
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
def Price (b e c k m q w : Nat) := b*4^k+e*3^k ≤ 2^k*(m+q)+c*w

theorem collect (m q w : Cut → Nat) {a n z : Nat}
    (ma : Greylag.four m=2*a) (qa : Greylag.four q≤2*n) (wa : Greylag.four w=z)
    (l : ∀ v : Fin 3, Price b e c k (m (some v)) (q (some v)) (w (some v)))
    (s : Price b 0 c k (m none) (q none) (w none)) :
    Price b e c (k+1) a n z := by
  have m' := congrArg (fun v => 2^k*v) ma
  have q' := Nat.mul_le_mul_left (2^k) qa
  have w' := congrArg (fun v => c*v) wa
  have l0 := l 0
  have l1 := l 1
  have l2 := l 2
  simp only [Price,Greylag.four,Nat.mul_add,Nat.zero_mul] at m' q' w' l0 l1 l2 s ⊢
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,
    ←Nat.mul_assoc b,←Nat.mul_assoc e,Nat.mul_assoc (2^k) 2 a,
    Nat.mul_assoc (2^k) 2 n]
  omega

end Ternary.Bluefinch
