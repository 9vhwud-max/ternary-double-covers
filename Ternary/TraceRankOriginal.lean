import Ternary.TraceRankBudget

/-! Transfer to an arbitrary list in the original problem. -/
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
open TraceStar (word ids Loose)

theorem original (g : Double P) :
    ∃ A : List (Pt n), ∃ R q, P.Perm (family (word A) (ids A)++R) ∧
      Loose R ∧ Measures R q ∧
      P.length+q=2^n+correction (word A) (ids A)+touching (word A) (ids A)+R.length := by
  obtain ⟨A,R,v,h,m,e⟩ := TraceStar.actual g
  obtain ⟨q,b,_⟩ := TraceVolume.exactCost (TraceStar.all A) m
  exact ⟨A,R,q,v,h,b,by rw [e,audit (TraceStar.all A) m b]⟩

theorem deficit (g : Double P) {j : Nat} (u : P.length+j=2^n) :
    ∃ A : List (Pt n), ∃ R D, P.Perm (family (word A) (ids A)++R) ∧
      Loose R ∧ (∀ x∈D, Region R x) ∧ Free Even D ∧ Detects R D ∧
      D.length=j+correction (word A) (ids A)+touching (word A) (ids A)+R.length := by
  obtain ⟨A,R,q,v,h,m,e⟩ := original g
  obtain ⟨D,b,f,t,rfl⟩ := m.1
  exact ⟨A,R,D,v,h,b,f,t,by omega⟩

end Ternary.TraceRank
