import Ternary.TraceStarEnumerate

/-! Measurements determined entirely by the residual family. -/
namespace Ternary.TraceVolume
open Cycle Lift
set_option maxHeartbeats 10540000
set_option maxRecDepth 10546

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceSpan (Reads Outside)
open TraceCount (sealedList correction)
open TraceSpace (Rank)
variable {R P : List (Box n)} {A : List (Pt n)}
open TracePoint (point pair iffHit)
open TraceSlot (family owners tallyOwners)
def Region (R : List (Box n)) (x : Pt n) := 0<tally R (point x)

def Detects (R : List (Box n)) (B : List (Pt n)) :=
  ∀ f, Even f → Null B f → ∀ x, Region R x → f x=false

def Measures (R : List (Box n)) (q : Nat) :=
  (∃ B, (∀ x∈B, Region R x) ∧ Free Even B ∧ Detects R B ∧ B.length=q) ∧
    ∀ B, Detects R B → q≤B.length

theorem equivalence (h : All L) (g : Double (family w L++R)) :
    Detects R B ↔ Reads w B := by
  constructor
  · intro t f p q x a
    apply Classical.byContradiction
    intro z
    rw [t f p q x ((TraceBind.positive h g).mp z)] at a
    contradiction
  intro t f p q x u
  exact TraceFace.zero (t f p q) ((TraceBind.positive h g).mpr u)

theorem unique {u v : Nat} (a : Measures R u) (b : Measures R v) : u=v := by
  obtain ⟨B,_,_,m,rfl⟩ := a.1
  obtain ⟨D,_,_,e,rfl⟩ := b.1
  exact Nat.le_antisymm (a.2 _ e) (b.2 _ m)

end Ternary.TraceVolume
