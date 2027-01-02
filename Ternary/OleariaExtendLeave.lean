import Ternary.OleariaExtendFilter

/-! Drop an available unused test. -/
namespace Ternary.OleariaExtend
open Cycle Lift
set_option maxHeartbeats 21350000
set_option maxRecDepth 21356

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
variable {a b t r j : Nat} {H J L : List (α → Bool)}
open NerineEvent NerineRegion NerineBudget
open OleariaFilter
open OleariaHold
open OleariaPins
open OleariaRetain
open OleariaIncrease
open OleariaMinimal
open OleariaDelete
open OleariaFull
open OleariaTrigger
open OleariaShift
open OleariaLimit
theorem leave (h : Roof u a X P (p::R)) : Roof u a X P R :=
  lower h (.refl _) ((List.Sublist.refl R).cons p)

theorem ignore (h : Roof u a X (p::P) R) : Roof u a X P R :=
  lower h ((List.Sublist.refl P).cons p) (.refl _)

end Ternary.OleariaExtend
