import Ternary.SorrelChooseRetention

/-! An arbitrary coefficient in the numerical cutoff. -/
namespace Ternary.SorrelCluster
open Cycle Lift
set_option maxHeartbeats 15360000
set_option maxRecDepth 15366

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
open SorrelBroad (heavy)
open SorrelDemandSet (fresh joint)
open SorrelShiftLoss (pairs)
open SorrelAllFace (Escape)
open SorrelSmallBody (own)
variable {P : List (Point n)} {y : Point n}
open SorrelPatchWord (past)
open SorrelTotals (Trail)

open SorrelBridgeSet (limit)
open SorrelSafe (risks)
variable {L : List (Box n)} {Q : List (Point n)} {t : Nat}
open SorrelSeed (draw)
open SorrelFaceHit (Budget bill)
variable {f : List (Point n) → Point n → Rat}
open SorrelPrescribe (keep)
theorem scale {p q C : Nat} (h : 0<q)
    (s : C^q*(4^q)^n≤(3^q*2^p)^n) (u : p*n≤q*m) :
    C*2^n*2^n≤3^n*2^m := by
  have a (x : Nat) : (x^q)^n=(x^n)^q := by rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  rw [Nat.mul_pow (3^q) (2^p) n,a 4,a 3,←Nat.pow_mul (2:Nat) p n] at s
  have v := Nat.le_trans s (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))
  rw [Nat.mul_comm q m,Nat.pow_mul 2 m q,←Nat.mul_pow,←Nat.mul_pow _ ((2^m)) q] at v
  rw [Nat.mul_assoc C,←Nat.mul_pow]
  by_cases r : 3^n*2^m<C*(2*2)^n
  · have k := Nat.pow_lt_pow_left r (show q≠0 by omega)
    exact False.elim ((Nat.not_lt_of_ge v) k)
  exact Nat.le_of_not_gt r

end Ternary.SorrelCluster
