import Ternary.TraceBindRest

/-! Separate the pair boxes of any list without identifying repetitions. -/
namespace Ternary.TraceStar
open Cycle Lift
set_option maxHeartbeats 10530000
set_option maxRecDepth 10536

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
def Loose (R : List (Box n)) := ∀ b∈R, ∀ x : Pt n, pair x≠b

theorem separate (P : List (Box n)) :
    ∃ A : List (Pt n), ∃ R, P.Perm (A.map pair++R) ∧ Loose R := by
  induction P with
  | nil => exact ⟨[],[],.refl _,fun _ h => by simp at h⟩
  | cons b P ih =>
    obtain ⟨A,R,q,z⟩ := ih
    by_cases e : ∃ x : Pt n, pair x=b
    · obtain ⟨x,rfl⟩ := e
      exact ⟨x::A,R,q.cons _,z⟩
    refine ⟨A,b::R,(q.cons _).trans List.perm_middle.symm,?_⟩
    intro a h x
    rcases List.mem_cons.mp h with v|v
    · subst a; exact fun t => e ⟨x,t⟩
    exact z a v x

theorem transfer (g : Double P) (q : P.Perm R) : Double R := by
  intro x
  have e : tally P x=tally R x := (q.map fun b => hit b x).sum_nat
  exact e.symm.trans (g x)

end Ternary.TraceStar
