import Ternary.SkylitMassWeight

/-! Each selected point contributes equally inside its own occurrence. -/
namespace Ternary.SkylitMass
open Cycle Lift
set_option maxHeartbeats 11720000
set_option maxRecDepth 11726

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point)
open IbisRegion (Set rank)
open IbisSlice (comp)
open IbisOrder (cup)
open IbisLift (part)
open IbisSettle (Win read)
open IbisWindow (windows)
open IbisFour (dim Supported)
open IbisBound (sig)
open IbisTilt (Incl cap)
open IbisPrice (full)
open IbisPoint (price Selection Test)
open TernShift (Dark Paired Visible)
open TernPhase (bit)
variable {n r : Nat} {x : Pt n} {a b c : Fin 3}
variable {X Y Z : Set n} {P Q : Set (n+1)} {g : Box n}
variable {L M R : List (Box n)} {w : Win n}
open SkylitCore (core)
open SkylitSum (enclosed through)
open SkylitRegion (mass)
open SkylitDark (Safe Demand debt)
open SkylitInside (total)
open SkylitPoint (volume)
def pick (f : Fin 3 → Nat) (s : Side) (a : Fin 3) :=
  if s.hit a=1 then f a else 0

def fee (f : Fin 3 → Nat) (s : Side) :=
  pick f s 0+pick f s 1+pick f s 2

theorem formula (P : Set (n+1)) (s : Side) (g : Box n) :
    share (n:=n+1) (s,g) P=factor s*fee (fun a => share g (part P a)) s := by
  change factor s*unit g*volume (cap P (sig (n:=n+1) (s,g)))=_
  rw [SkylitPoint.branches,Nat.mul_assoc,Nat.mul_add (unit g),
    Nat.mul_add (unit g),fixed,fixed,fixed]
  rfl

theorem one (f : Fin 3 → Nat) (a : Fin 3) : fee f (.one a)=f a := by
  rcases (show ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 by decide) a with rfl|rfl|rfl <;>
    simp [fee,pick,Side.hit]

theorem two (k : Nat) (a : Fin 3) :
    fee (fun _ => k) (.omitOne a)=k+k := by
  rcases (show ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 by decide) a with rfl|rfl|rfl <;>
    simp [fee,pick,Side.hit]

end Ternary.SkylitMass
