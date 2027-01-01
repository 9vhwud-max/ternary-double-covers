import Ternary.TernWireBudget

/-! Distinguishing precisely the all-pair occurrences by odd-star weight. -/
namespace Ternary.TernTest
open Cycle Lift
set_option maxHeartbeats 11550000
set_option maxRecDepth 11556

open TraceLine (Pt Even)
open TraceShell (grow)
open TracePoint (point pair)
open IbisRegion (Set rank)
open IbisSlice (comp add)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows charge cost)
open IbisFour (dim Supported)
open IbisNonzero (Live)
open IbisBound (sig)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3}
variable {X Y : Set n} {g q : Box n} {L M : List (Box n)} {w : Win n}
open TernVolt (Field integral)
open TernWave (wave coeff)
open TernShift (level height Paired Dark Visible)
open IbisWhole (shade)
def flag (g : Box n) := if O (sig g)=0 then 1 else 0

def pairs (L : List (Box n)) := (L.map flag).sum

theorem detects (g : Box n) : flag g=1 ↔ ∃ x, pair x=g := by
  constructor
  · intro h
    rcases IbisExterior.eitherCost g with t|t
    · have u : 0<2^n := Nat.pow_pos (by decide)
      simp [flag] at h
      omega
    exact t.1
  rintro ⟨x,rfl⟩
  simp [flag,(IbisExterior.pure x).2]

theorem leaf (g : Box n) :
    2*E (sig g)=2^n*(1+flag g) ∧ 2*O (sig g)+2^n*flag g=2^n := by
  rcases IbisExterior.eitherCost g with t|⟨⟨x,rfl⟩,u,v⟩
  · have a : 0<2^n := Nat.pow_pos (by decide)
    have e : O (sig g)≠0 := by omega
    simp [flag,e,t]
  rw [(detects _).mpr ⟨x,rfl⟩,u,v]
  omega

end Ternary.TernTest
