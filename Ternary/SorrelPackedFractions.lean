import Ternary.SorrelPackedGeneral

/-! Explicit thresholds at three sevenths and five twelfths. -/
namespace Ternary.SorrelPacked
open Cycle Lift
set_option maxHeartbeats 15170000
set_option maxRecDepth 15176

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
theorem general {p q t : Nat} (h : 0<q)
    (c : 4^q≤3^q*2^p) (s : 2^q*(4^q)^t≤(3^q*2^p)^t)
    (w : t≤n) (u : p*n≤q*m) (l : A.length≤2^n) : LowCost A m :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l))
    (numeric h (extend c s w) u)

theorem seven (s : 84≤n) (u : 3*n≤7*m) (l : A.length≤2^n) : LowCost A m :=
  general (by decide) (by decide) (by decide +kernel) s u l

theorem twelve (s : 640≤n) (u : 5*n≤12*m) (l : A.length≤2^n) : LowCost A m :=
  general (by decide) (by decide) (by decide +kernel) s u l

end Ternary.SorrelPacked
