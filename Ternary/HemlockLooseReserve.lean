import Ternary.HemlockThetaBudget

/-! A triangular family of cycles avoiding all tests. -/
namespace Ternary.HemlockLoose
open Cycle Lift
set_option maxHeartbeats 13190000
set_option maxRecDepth 13196

open IbisSettle (Win)
open IbisWindow (windows front push)
open TraceList (Linear Null Free Total reduceAt)
open TernShift (Paired Dark)
open SkylitInside (total)
variable {n : Nat}
open HemlockGraph (Letter Band Gate Gates pay send collect)
variable {g : Gate} {D : Gates n} {F G H K : Band n}
variable {P Q : Band (n+1)} {w : Win n} {a : Letter} {L : List (Box n)}
open HemlockTrack (row parts diff Closed)
open HemlockSplit (form left right)
open HemlockPeak (vac)
variable {k : Nat}
open HemlockTurn (level Deep)
variable {A B C : List (Win n)}
open HemlockStart (pivots)
open HemlockColors (Matches)
open TernMeasure (count)
open HemlockFixed (restrict)
open TraceLine (Pt)
open IbisSettle (read)
open IbisBound (sig)
open HemlockProject (lit)
open HemlockTheta (extra Hidden)
theorem select (D : Gates n) (p : Paired L) (B : List (Win n)) :
    ∃ C, Free (Hidden D L B) C ∧ (∀ w∈C, w∈pivots n) ∧
      4^n+2^n+extra L ≤ 2^n*L.length+2*B.length+2*C.length := by
  obtain ⟨C,c,r,a⟩ := HemlockFixed.trim (HemlockTrack.linear D)
    (HemlockPress.free D) (lit L ++ B)
  refine ⟨C,HemlockFixed.weaken ?_ c,r,?_⟩
  · rintro F ⟨h,t⟩
    exact ⟨h,(fun w e => t w (List.mem_append.mpr (Or.inl e))),
      (fun w e => t w (List.mem_append.mpr (Or.inr e)))⟩
  rw [List.length_append] at a
  have u := HemlockColors.length n
  have b := HemlockTheta.account p
  omega

theorem outside (t : Free (Hidden D L B) C) (a : w∈C) :
    Dark L w ∧ w∉B := by
  induction C with
  | nil => cases a
  | cons y C ih =>
    obtain ⟨⟨F,p,q,_⟩,c⟩ := t
    rcases List.mem_cons.mp a with rfl|s
    · exact ⟨HemlockTheta.supported p q,fun e => by rw [p.2.2 _ e] at q; contradiction⟩
    exact ih c s

end Ternary.HemlockLoose
