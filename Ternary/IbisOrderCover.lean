import Ternary.IbisPriceWhole

/-! Union of two Boolean regions and its coordinate order. -/
namespace Ternary.IbisOrder
open Cycle Lift
set_option maxHeartbeats 10770000
set_option maxRecDepth 10776

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
def cup (X Y : Set n) : Set n := fun x => X x || Y x

theorem test : cup X Y x=true ↔ X x=true ∨ Y x=true := by
  simp [cup]

theorem left (X Y : Set n) : rank X≤rank (cup X Y) :=
  IbisPrice.mono fun _ h => test.mpr (Or.inl h)

theorem right (X Y : Set n) : rank Y≤rank (cup X Y) :=
  IbisPrice.mono fun _ h => test.mpr (Or.inr h)

theorem swap (X Y : Set n) : cup X Y=cup Y X := by
  funext x; exact Bool.or_comm _ _

theorem assoc (X Y Z : Set n) : cup (cup X Y) Z=cup X (cup Y Z) := by
  funext x; exact Bool.or_assoc _ _ _

end Ternary.IbisOrder
