import Ternary.GroveExtendDensity

/-! Passing to a denser collection of physical slices. -/
namespace Ternary.GroveExtend
open Cycle Lift
set_option maxHeartbeats 9500000
set_option maxRecDepth 9506

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
open GroveRoot (left right tagL tagR)
variable {s : R.Key → Nat} {f : P.Key → Nat} {g : Q.Key → Nat}
open GroveLabels (Shift Match column)
variable {L : List (Slice R P)} {D : List R.Key}
  {T : List (R.Key × Slice R Q)} {X : List Q.Key}
open GroveRead (Stack Level view)
variable {i z : R.Key} {Y : List P.Key}
open GroveLive (old)
open GroveEcho (layer)
theorem next (h : Match s f L) (q : 2*L.length<P.keys.length)
    (p : n*P.keys.length≤scale R*L.length) : Ready R s (n+1) := by
  obtain ⟨Q,g,T,X,u,x,t⟩ := GroveInsert.fill h q p (ForkBoard.distinct R)
  refine ⟨tensor R Q,GroveLabels.add R Q s g,GrovePoint.allLines T X,
    GrovePoint.matched u,?_⟩
  rw [GroveForest.cells,GrovePoint.count]
  exact advance x t

def Dense (R : Floor) (s : R.Key → Nat) :=
  ∃ P : Floor, ∃ f : P.Key → Nat, ∃ L : List (Slice R P),
    Match s f L ∧ P.keys.length≤2*L.length

theorem iterate (R : Floor) (s : R.Key → Nat) (n : Nat) : Dense R s ∨ Ready R s n := by
  induction n with
  | zero => exact .inr (empty R s)
  | succ n ih =>
    rcases ih with h|⟨P,f,L,h,t⟩
    · exact .inl h
    by_cases e : P.keys.length≤2*L.length
    · exact .inl ⟨P,f,L,h,e⟩
    exact .inr (next h (Nat.lt_of_not_ge e) t)

end Ternary.GroveExtend
