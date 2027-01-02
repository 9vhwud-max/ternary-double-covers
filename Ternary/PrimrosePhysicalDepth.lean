import Ternary.PrimrosePhysicalFace

/-! Find a shallow missed point and certify the entire lower face. -/
namespace Ternary.PrimrosePhysical
open Cycle Lift
set_option maxHeartbeats 23560000
set_option maxRecDepth 23566

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimroseCover PrimroseGap PrimroseLevel PrimroseHalf PrimroseGuard
open NerineTransfer NerineJoin
variable {B : α → Box d} {c : Col α} {t : Fin 3}
open PrimroseRead
open PrimroseIndex
open PrimroseSelect
open PrimroseTrace
open PrimroseSkip
open PrimrosePoint
open PrimroseEquate
open PrimroseDepth
open PrimroseHole
open PrimrosePositive
theorem depth_bound (h : Double (U++V)) (e : Synced U V)
    (v : (U++V).length < 2*2^d) :
    ∃ x, tally U x=0 ∧ (∀ y, depth y<depth x → 0<tally U y) ∧
      2^(depth x)*(2*2^d-(U++V).length) ≤ 2^d ∧
      ∀ y : Point d, (pick id y).Sublist (pick id x) → depth y<depth x →
        tally U y=1 ∧ tally V y=1 := by
  obtain ⟨b,p,R,s,_,_,z,_⟩ := inverse h e v
  obtain ⟨y,_,_,a⟩ := site h e s z
  have least : ∀ n, (∃ x, tally U x=0 ∧ depth x≤n) →
      ∃ x, tally U x=0 ∧ ∀ y, depth y<depth x → 0<tally U y := by
    intro n
    induction n with
    | zero =>
      rintro ⟨x,t,l⟩
      exact ⟨x,t,fun _ j => by omega⟩
    | succ n ih =>
      rintro ⟨x,t,l⟩
      by_cases r : ∃ x, tally U x=0 ∧ depth x≤n
      · exact ih r
      exact ⟨x,t,fun y j => Nat.pos_of_ne_zero (fun g => r ⟨y,g,by omega⟩)⟩
  obtain ⟨x,t,l⟩ := least d ⟨y,a,height y⟩
  refine ⟨x,t,l,?_,face h e b x t l⟩
  have r := price h e l
  rw [Nat.mul_sub]
  omega

end Ternary.PrimrosePhysical
