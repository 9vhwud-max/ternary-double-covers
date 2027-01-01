import Ternary.IbisWholeParity

/-! Additive total and even-only budgets for arbitrary lists. -/
namespace Ternary.IbisWhole
open Cycle Lift
set_option maxHeartbeats 11030000
set_option maxRecDepth 11036

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
open IbisNonzero (Live)
open IbisFour (dim Supported)

open TracePoint (point pair)
variable {g q : Box n} {L M : List (Box n)}
open IbisBound (sig)
open TraceStar (Loose)
theorem total (L : List (Box n)) : E (shade L)+O (shade L)≤L.length*2^n := by
  induction L with
  | nil =>
    rw [zero,(IbisWide.nil n).1,(IbisWide.nil n).2]
    simp
  | cons g L ih =>
    have a : E (shade (g::L))≤E (sig g)+E (shade L) := by
      rw [cons]; exact IbisParity.sub _ _ _
    have b : O (shade (g::L))≤O (sig g)+O (shade L) := by
      rw [cons]; exact IbisParity.sub _ _ _
    have c := IbisExterior.cost g
    rw [List.length_cons,Nat.succ_mul L.length]
    omega

theorem balanced (h : Loose L) : 2*E (shade L)≤L.length*2^n := by
  induction L with
  | nil => rw [zero,(IbisWide.nil n).1]; simp
  | cons g L ih =>
    have a : E (shade (g::L))≤E (sig g)+E (shade L) := by
      rw [cons]; exact IbisParity.sub _ _ _
    have b := (IbisExterior.balanced (h g (by simp))).1
    have v := ih (fun z hz => h z (List.mem_cons_of_mem g hz))
    rw [List.length_cons,Nat.succ_mul L.length]
    omega

end Ternary.IbisWhole
