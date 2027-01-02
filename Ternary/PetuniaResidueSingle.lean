import Ternary.PetuniaPairingPressure

/-! A row cap of one forces positional disjointness. -/
namespace Ternary.PetuniaResidue
open Cycle Lift
set_option maxHeartbeats 22440000
set_option maxRecDepth 22446

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaThin
open PetuniaPair
open PetuniaContext
open PetuniaBase
open PetuniaPairing
theorem unique_rows (s : ∀ q, (arms D q).length≤1) : Free D := by
  induction D with
  | nil => exact .nil
  | cons d D ih =>
    refine .cons ?_ (ih ?_)
    · intro e a q u v
      have b := s q
      have w := (List.length_filter_pos_iff (p:=fun f : Entry α => has f.arm q)).mpr
        ⟨e,a,present.mpr v⟩
      simp only [arms,List.filter_cons,present.mpr u,ite_true,List.length_cons] at b
      omega
    intro q
    have t := s q
    unfold arms at t ⊢
    rw [List.filter_cons] at t
    split at t <;> simp_all only [List.length_cons] <;> omega

end Ternary.PetuniaResidue
