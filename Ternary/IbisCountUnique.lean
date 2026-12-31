import Ternary.IbisWindowCharge

/-! The ternary window list has no repetitions. -/
namespace Ternary.IbisCount
open Cycle Lift
set_option maxHeartbeats 10890000
set_option maxRecDepth 10896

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
theorem pushed (a : Option (Fin 3)) {Q : List (Win n)} (t : Q.Nodup) :
    (IbisWindow.front a Q).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ t
  intro u v e h
  exact e (congrArg (fun z : Win (n+1) => z.2) h)

theorem starts {a : Option (Fin 3)} {Q : List (Win n)} {z : Win (n+1)}
    (t : z∈IbisWindow.front a Q) : z.1=a := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp t
  rfl

theorem distinct (n : Nat) : (windows n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩
  | succ n ih =>
    rw [windows,List.nodup_append,List.nodup_append,List.nodup_append]
    refine ⟨⟨⟨pushed _ ih,pushed _ ih,?_⟩,pushed _ ih,?_⟩,pushed _ ih,?_⟩ <;>
      intro a u b v e <;> subst b
    all_goals try simp only [List.mem_append] at u
    · have k := (starts u).symm.trans (starts v); contradiction
    · rcases u with u|u <;> have k := (starts u).symm.trans (starts v) <;> contradiction
    rcases u with (u|u)|u <;> have k := (starts u).symm.trans (starts v) <;> contradiction

end Ternary.IbisCount
