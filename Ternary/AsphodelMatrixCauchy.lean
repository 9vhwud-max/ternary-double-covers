import Ternary.AsphodelGuardSecond

/-! A support-sensitive inequality for widths. -/
namespace Ternary.AsphodelMatrix
open Cycle Lift
set_option maxHeartbeats 16820000
set_option maxRecDepth 16826

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
open AsphodelDial
open AsphodelGuard
abbrev RowPoint (d : Nat) := Window d × Fin d

def by_row (f : RowPoint d → Nat) :=
  Brant.tally (fun z => sumI (fun k => f (z,k)))

def all_row (d : Nat) : Measure (RowPoint d) := by
  refine ⟨by_row,?_,?_,?_⟩
  · intro f h p
    exact census_mono 1 1 fun z => sumI_mono fun k => p (z,k)
  · intro f h; simp only [by_row,sumI_add,tally_add]
  intro a f; simp only [by_row,sumI_mul,tally_mul]

theorem width_cauchy (g : Upright L) :
    (Brant.tally (population L))^2≤Brant.tally (active L)*Brant.tally (energy L) := by
  have e := (all_row d).support (fun r => width L r.1 r.2)
    (fun r => live L r.1 r.2) 1 (fun r => width_support g r.1 r.2)
  rw [Nat.one_mul] at e
  exact e

end Ternary.AsphodelMatrix
