import Ternary.IbisUnionGlue

/-! The submodular inequality in three-region form. -/
namespace Ternary.IbisUnion
open Cycle Lift
set_option maxHeartbeats 10790000
set_option maxRecDepth 10796

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
theorem sub (X Y Z : Set n) :
    rank X + rank (cup (cup X Y) Z) ≤ rank (cup X Y)+rank (cup X Z) := by
  obtain ⟨C,p,c⟩ := IbisPrice.witness X
  obtain ⟨A,_,u,a⟩ := IbisAugment.diff p Y
  obtain ⟨B,_,v,b⟩ := IbisAugment.diff p Z
  have t := IbisPrice.upper (glue u v)
  rw [List.length_append,List.length_append] at t
  omega

theorem two (X Y : Set n) : rank (cup X Y)≤rank X+rank Y := by
  have e (Z : Set n) : cup (IbisPrice.nil n) Z=Z := by
    funext x; exact Bool.false_or (Z x)
  have m := sub (IbisPrice.nil n) X Y
  rw [IbisPrice.void,e,e] at m
  omega

end Ternary.IbisUnion
