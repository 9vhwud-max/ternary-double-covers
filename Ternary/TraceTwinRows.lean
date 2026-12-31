import Ternary.TraceTwinJoint

/-! Each sealed occurrence needs a full set of test contacts in the other family. -/
namespace Ternary.TraceTwin
open Cycle Lift
set_option maxHeartbeats 10720000
set_option maxRecDepth 10726

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
variable {ι : Type} {w : ι → Pt n} {i j k r : ι} {L C : List ι}
open TraceBand (Thin Twice Inside)
open TraceFace (color Sealed)
open TraceDefect (All)
open TraceEven (Anchor)
open TraceCount (sealedList correction)
open TraceSlot (owners)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {Y Z : List (Pt n)}
open TracePlane (row cost)
theorem represented (q : Joint w v Y) (s : Sealed w i) :
    TraceJoin.Represents v (w i) (row (w i) Y) := by
  intro a b p x t u r
  obtain ⟨j,k,e,f,g⟩ := s x t
  by_cases z : i=j
  · subst j
    obtain ⟨y,l,m,_,c,d⟩ := q i k e a b p x t g u r
    exact ⟨y,TracePlane.mem.mpr ⟨l,m⟩,c,d⟩
  obtain ⟨y,l,m,_,c,d⟩ := q i j z a b p x t f u r
  exact ⟨y,TracePlane.mem.mpr ⟨l,m⟩,c,d⟩

theorem score (e : Thin v) (k : All M) (q : Joint w v Y) (s : Sealed w i) :
    (sealedList v M).length - correction v M ≤ (row (w i) Y).length :=
  Nat.sub_le_iff_le_add.mpr (TraceJoin.count e k (represented q s))

end Ternary.TraceTwin
