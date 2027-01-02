import Ternary.PeonyFlipEven

/-! A difference of two assignments gives the parity difference. -/
namespace Ternary.PeonyFlip
open Cycle Lift
set_option maxHeartbeats 22250000
set_option maxRecDepth 22256

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyOrder
open PeonyTransport
open PeonyRead
open PeonySafe
open PeonyGate
open PeonyRoot
open PeonyOrigin
open PeonyChoose
open PeonyRest
open PeonyFeed
open PeonyExtend
open PeonyMaximal NerineCells
variable {D E F : List (Entry α)} {d e f : Entry α}
open PeonySplit
open PeonyDecode
open PeonyData
open PeonyRecovery
open PeonyTop
open PeonyCap
open PeonyWings
theorem toggle (n : P.Nodup) (h : ∀ r∈P, r x=(test p r == test q r)) :
    code P x=(has P p == has P q) := by
  induction P with
  | nil => simp [code,has]
  | cons r P ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    rw [more,h r List.mem_cons_self,ih v (fun _ s => h _ (List.mem_cons_of_mem _ s))]
    by_cases a : p=r
    · subst p
      by_cases b : q=r
      · subst q;simp [has,test]
      simp [has,test,u,b]
    by_cases b : q=r
    · subst q;simp [has,test,u,a]
    have l : has (r::P) p=has P p := by simp [has,a]
    have m : has (r::P) q=has P q := by simp [has,b]
    simp [l,m,test,a,b]

end Ternary.PeonyFlip
