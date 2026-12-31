import Ternary.TraceResultStrict

/-! Equal prices fix the union of all sealed boxes. -/
namespace Ternary.TraceResult
open Cycle Lift
set_option maxHeartbeats 10490000
set_option maxRecDepth 10496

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

open TraceSpace (Rank)
variable {κ : Type} {v : κ → Pt n} {M : List κ} {u z : Nat}
open TraceBoard (Nested)
def Hull (w : ι → Pt n) (x : Pt n) := ∃ i, Sealed w i ∧ Hit (w i) x

theorem support (d : Thin w) (h : All L) :
    Hull w x ↔ ∃ f, Even f ∧ Inside w f ∧ f x=true := by
  constructor
  · rintro ⟨i,q,t⟩
    refine ⟨_,TraceSplit.even (w i),?_,TraceSplit.present t⟩
    intro y m
    by_cases a : Hit (w i) y
    · exact q y a
    rw [TraceSplit.vacant a] at m
    contradiction
  rintro ⟨f,p,s,t⟩
  obtain ⟨i,j,u,b,c⟩ := s x t
  obtain ⟨r,m⟩ := TraceEven.select w i
  have k := (TraceEven.basis d h p s m).1
  by_cases z : Sealed w i
  · exact ⟨i,z,b⟩
  by_cases l : Sealed w j
  · exact ⟨j,l,c⟩
  rw [←TraceFace.recover d p s u b c r,k i z,k j l] at t
  contradiction

theorem hull (d : Thin w) (h : All L) (e : Thin v) (k : All M) (g : Nested w v)
    (q : (sealedList w L).length+correction v M=(sealedList v M).length+correction w L)
    (x : Pt n) : Hull w x ↔ Hull v x := by
  obtain ⟨u,a,y⟩ := TraceSpace.minimum d h
  obtain ⟨z,b,t⟩ := TraceSpace.minimum e k
  have eq : z=u := by omega
  subst z
  rw [support d h,support e k]
  exact exists_congr fun f => and_congr_right fun p => and_congr_left' (same g a b p)

end Ternary.TraceResult
