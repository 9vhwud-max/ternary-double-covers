import Ternary.TraceVolumeRegion

/-! The exact count using only the physical residual and a sealed statistic. -/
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
theorem exactCost (h : All L) (g : Double (family w L++R)) :
    ∃ q, Measures R q ∧ (sealedList w L).length+q=2^n+correction w L := by
  obtain ⟨q,a,z⟩ := TraceSpace.minimum (TraceBind.thin h g) h
  obtain ⟨D,b,f,t,rfl⟩ := a.1
  exact ⟨D.length,⟨⟨D,fun x m => (TraceBind.positive h g).mp (b x m),
    f,(equivalence h g).mpr t,rfl⟩,fun _ u => a.2.1 _ ((equivalence h g).mp u)⟩,z⟩

theorem sealedIff (h : All L) (g : Double (family w L++R)) :
    Sealed w i ↔ ∀ x, Hit (w i) x → tally R (point x)=0 := by
  exact ⟨fun t x b => (TraceBind.covered h g).mp (t x b),
    fun t x b => (TraceBind.covered h g).mpr (t x b)⟩

end Ternary.TraceVolume
