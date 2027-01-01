import Ternary.IbisPartitionPoint

/-! Inclusion and intersections of regions. -/
namespace Ternary.IbisTilt
open Cycle Lift
set_option maxHeartbeats 11070000
set_option maxRecDepth 11076

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
open IbisSlice (comp)
open IbisPrice (full)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisWhole (shade)
variable {n d : Nat} {x y : Pt n} {A B : List (Pt n)}
variable {X Y Z W U : Set n} {g : Box n} {L M : List (Box n)}
def Incl (X Y : Set n) := ∀ x, X x=true → Y x=true

def cap (X Y : Set n) : Set n := fun x => X x && Y x

theorem inside : cap X Y x=true ↔ X x=true ∧ Y x=true := by simp [cap]

theorem refl (X : Set n) : Incl X X := fun _ h => h

theorem trans (a : Incl X Y) (b : Incl Y Z) : Incl X Z := fun z t => b z (a z t)

theorem both (u : Incl Z X) (v : Incl Z Y) : Incl Z (cap X Y) :=
  fun z h => inside.mpr ⟨u z h,v z h⟩

theorem left (X Y : Set n) : Incl X (cup X Y) :=
  fun _ t => IbisOrder.test.mpr (Or.inl t)

theorem right (X Y : Set n) : Incl Y (cup X Y) :=
  fun _ t => IbisOrder.test.mpr (Or.inr t)

end Ternary.IbisTilt
