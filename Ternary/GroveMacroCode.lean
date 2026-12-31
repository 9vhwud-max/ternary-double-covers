import Ternary.GroveBulkBuild

/-! A fixed auxiliary alphabet distinguishing the individual board keys. -/
namespace Ternary.GroveMacro
open Cycle Lift
set_option maxHeartbeats 9590000
set_option maxRecDepth 9596

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice)
open GroveLabels (Shift Match column)
open ForkSeat (Seat boxes)
open ForkLetters (Clears Good)
open ForkChart (Trade)
open ForkProof (Room)
variable {F A : Nat} {s : R.Key → Nat} {f : P.Key → Nat}
  {L : List (Slice R P)}
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
set_option exponentiation.threshold 1024
theorem numbering (L : List α) : ∃ c : α → Nat,
    (∀ x∈L, c x<L.length) ∧ (∀ x∈L, ∀ y∈L, c x=c y → x=y) := by
  classical
  induction L with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨c,h,m⟩ := ih
    refine ⟨fun x => if x=a then 0 else c x+1,?_,?_⟩
    · intro x e
      rw [List.length_cons]
      dsimp only
      split
      · exact Nat.zero_lt_succ _
      next v => exact Nat.succ_lt_succ (h x ((List.mem_cons.mp e).resolve_left v))
    intro x i y j t
    by_cases k : x=a
    · subst x; by_cases l : y=a
      · exact l.symm
      simp [l] at t
    by_cases l : y=a
    · simp [l,k] at t
    simp [l,k] at t
    exact m _ ((List.mem_cons.mp i).resolve_left k) _ ((List.mem_cons.mp j).resolve_left l) t

theorem code (P : Floor) : ∃ c : P.Key → Nat, ∀ x y,
    c x%P.keys.length=c y%P.keys.length → x=y := by
  obtain ⟨c,h,m⟩ := numbering P.keys
  refine ⟨c,?_⟩
  intro x y t
  rw [Nat.mod_eq_of_lt (h _ (P.all x)),Nat.mod_eq_of_lt (h _ (P.all y))] at t
  exact m x (P.all x) y (P.all y) t

end Ternary.GroveMacro
