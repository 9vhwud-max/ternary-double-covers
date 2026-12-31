import Ternary.IbisLiftPrice

/-! The union and Boolean trace of three slices. -/
namespace Ternary.IbisThree
open Cycle Lift
set_option maxHeartbeats 10830000
set_option maxRecDepth 10836

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
def spread (P : Set (n+1)) : Set n :=
  cup (cup (part P 0) (part P 1)) (part P 2)

def trace (P : Set (n+1)) : Set n :=
  fun x => part P 0 x ^^ part P 1 x ^^ part P 2 x

theorem lower (P : Set (n+1)) : rank (trace P)≤rank (spread P) := by
  apply IbisPrice.mono
  intro x
  exact (show ∀ a b c : Bool, (a ^^ b ^^ c)=true → ((a || b) || c)=true
    by decide) (part P 0 x) (part P 1 x) (part P 2 x)

theorem prices (P : Set (n+1)) :
    rank (part P 0)+rank (cup (part P 1) (part P 2))≤rank P ∧
    rank (part P 1)+rank (cup (part P 0) (part P 2))≤rank P ∧
    rank (part P 2)+rank (cup (part P 0) (part P 1))≤rank P :=
  ⟨IbisLift.price P (by decide) (by decide),IbisLift.price P (by decide) (by decide),
    IbisLift.price P (by decide) (by decide)⟩

end Ternary.IbisThree
