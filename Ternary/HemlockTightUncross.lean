import Ternary.HemlockLiftReturn

/-! Equality cases for an arbitrary allowed deficiency. -/
namespace Ternary.HemlockTight
open Cycle Lift
set_option maxHeartbeats 12820000
set_option maxRecDepth 12826

open TraceLine (Pt Even)
open TraceList (Null Free Linear Total reduceAt)
open IbisRegion (Set rank Within points)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisFour (dim Supported)
open IbisPrice (full)
open IbisTilt (Incl cap)
open IbisCases (site scope)
open TwinstarMissing (less off)
open TwinstarCode (deg onSet)
variable {n d i j : Nat} {x y : Pt n} {A B C : List (Pt n)}
variable {U V J : Set n → Prop} {X Y Z W F G : Set n}
open HemlockRate (rate)
open HemlockPoint (Reads)
def Bound (U V : Set n → Prop) (X : Set n) (d : Nat) :=
  ∀ Y, Incl Y X → deg U Y ≤ rate V Y + d

def Tight (U V : Set n → Prop) (X : Set n) (d : Nat) (Y : Set n) :=
  Incl Y X ∧ deg U Y = rate V Y + d

def Positive (U V : Set n → Prop) (X : Set n) (d : Nat) (Y : Set n) :=
  Tight U V X d Y ∧ 0 < rate V Y

theorem split (u : Linear U) (v : Linear V) (b : Bound U V X d)
    (s : Tight U V X d Y) (t : Tight U V X d Z) :
    Tight U V X d (cap Y Z) ∧
    rate V (cap Y Z) + rate V (cup Y Z) = rate V Y + rate V Z := by
  have p : Incl (cap Y Z) X := fun _ h => s.1 _ (IbisTilt.inside.mp h).1
  have h := b _ p
  have j := b _ (IbisTilt.join s.1 t.1)
  have a := HemlockRate.sub (V:=V) v Y Z
  have c := TwinstarRegion.super (V:=U) u Y Z
  have e := s.2
  have f := t.2
  exact ⟨⟨p,by omega⟩,by omega⟩

end Ternary.HemlockTight
