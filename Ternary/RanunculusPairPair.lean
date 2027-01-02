import Ternary.RanunculusNarrowNegative

/-! No positive row has a singleton. -/
namespace Ternary.RanunculusPair
open Cycle Lift
set_option maxHeartbeats 24690000
set_option maxRecDepth 24696

open Lower Chart
open Joint Gannet Skylarkfinch Canopybird Whydah
variable {α : Type} {X : List α} {f : α → Int} {s t : α → Side}
variable {d k : Nat} {r : Point d} {q : Panel d}
variable {L : List (Item d)} {a : Item d}
open RanunculusSlot
open RanunculusTurn
open RanunculusTerms
open RanunculusSigns
open RanunculusLine
open RanunculusSmall
open RanunculusSpread
open RanunculusCapacity
open RanunculusLoss
open RanunculusBill
open RanunculusSingle
open RanunculusConvert
open RanunculusData
open RanunculusRows
open RanunculusSum
open RanunculusNarrow
theorem pairs (h : Square X s t f) (hp : countPos X f = 3)
    {a : α} (ha : a ∈ X) (hz : 0 < f a) :
    small (s a) = 0 ∧ small (t a) = 0 := by
  have h1 : pos (f a) * small (s a) ≤ singles X s f := member_le ha (fun b => pos (f b) * small (s b))
  have h2 : pos (f a) * small (t a) ≤ singles X t f := member_le ha (fun b => pos (f b) * small (t b))
  obtain ⟨u,v⟩ := onlyPairs h hp
  simp only [pos,ite_eq_left hz,Nat.one_mul,u,v] at h1 h2
  omega

end Ternary.RanunculusPair
