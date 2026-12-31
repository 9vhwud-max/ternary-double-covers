import Ternary.TraceVolumeExact

/-! An exact equality linking residual rank and the cover size. -/
namespace Ternary.TraceRank
open Cycle Lift
set_option maxHeartbeats 10550000
set_option maxRecDepth 10556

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
open TraceVolume (Region Detects Measures)
noncomputable def touching (w : ι → Pt n) (L : List ι) := L.length-(sealedList w L).length

theorem split (w : ι → Pt n) (L : List ι) :
    (sealedList w L).length+touching w L=L.length := by
  have e : (sealedList w L).length≤L.length := List.length_filter_le _ _
  unfold touching; omega

theorem audit (h : All L) (g : Double (family w L++R)) {q : Nat}
    (a : Measures R q) :
    L.length+R.length+q=2^n+correction w L+touching w L+R.length := by
  obtain ⟨z,m,b⟩ := TraceVolume.exactCost h g
  have c := TraceVolume.unique m a
  have e := split w L
  omega

theorem sufficient (h : All L) (g : Double (family w L++R))
    (t : Detects R B) (v : B.length≤correction w L+touching w L+R.length) :
    2^n≤L.length+R.length := by
  obtain ⟨q,a,_⟩ := TraceVolume.exactCost h g
  have c := audit h g a
  have e := a.2 _ t
  omega

end Ternary.TraceRank
