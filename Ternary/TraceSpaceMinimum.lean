import Ternary.TraceSpaceRank

/-! Simultaneous attainment of the two measurement extremal problems. -/
namespace Ternary.TraceSpace
open Cycle Lift
set_option maxHeartbeats 10470000
set_option maxRecDepth 10476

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
open TraceBasis (site keys)
open TraceCount (sealedList correction)
def Rank (w : ι → Pt n) (q : Nat) : Prop :=
  (∃ D, Outside w D ∧ Free Even D ∧ Reads w D ∧ D.length=q) ∧
    (∀ B, Reads w B → q≤B.length) ∧
    ∀ B, Outside w B → Free Even B → B.length≤q

theorem minimum (d : Thin w) (h : All L) :
    ∃ q, Rank w q ∧ (sealedList w L).length+q=2^n+correction w L := by
  obtain ⟨D,a,f,t,b⟩ := rank d h
  exact ⟨D.length,⟨⟨D,a,f,t,rfl⟩,fun _ u => TraceLink.compare d h a f u,
    fun _ v k => TraceLink.compare d h v k t⟩,b⟩

theorem unique {u v : Nat} (p : Rank w u) (q : Rank w v) : u=v := by
  obtain ⟨B,_,_,m,rfl⟩ := p.1
  obtain ⟨D,_,_,e,rfl⟩ := q.1
  exact Nat.le_antisymm (p.2.1 _ e) (q.2.1 _ m)

theorem cost {q : Nat} (d : Thin w) (h : All L) (p : Rank w q) :
    (sealedList w L).length+q=2^n+correction w L := by
  obtain ⟨D,b,f,t,rfl⟩ := p.1
  exact balance d h b f t

end Ternary.TraceSpace
