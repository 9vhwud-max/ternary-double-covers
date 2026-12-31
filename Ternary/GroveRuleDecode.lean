import Ternary.GroveRuleHalf

/-! Recovering the moving slice when the destination and zone are known. -/
namespace Ternary.GroveRule
open Cycle Lift
set_option maxHeartbeats 9510000
set_option maxRecDepth 9516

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
open GroveExtend (Dense scale)
open ForkLetters (Clears Good)
open ForkSeat (Seat boxes)
theorem motion {a : R.Key} (c : Clears s a) {e : Slice R P} (t : Shift s f e)
    (i : R.Key) : f (e.key i)=f (e.key a)+s i := by
  have h := t i a
  rw [(c a).mpr rfl,Nat.add_zero] at h
  exact h

theorem decode {p : Seat R} {a : R.Key} (c : Clears s a)
    (h : Match s f L) (g : Good s p) {e e' : Slice R P}
    (u : e∈L) (v : e'∈L) {i j : R.Key} (b : i∈p.zone) (d : j∈p.zone)
    (q : e.key i=e'.key j) (w : f (e.key a)=f (e'.key a)) :
    e=e' ∧ i=j := by
  have t := motion c (h.shift _ u) i
  rw [q,w,motion c (h.shift _ v) j] at t
  have z := g.2 i b j d (Nat.add_left_cancel t.symm)
  subst j
  exact ⟨GroveLabels.unique h u v q,rfl⟩

end Ternary.GroveRule
