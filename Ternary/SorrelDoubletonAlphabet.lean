import Ternary.SorrelPairsSidon

/-! A complete four-symbol testing list. -/
namespace Ternary.SorrelDoubleton
open Cycle Lift
set_option maxHeartbeats 13810000
set_option maxRecDepth 13816

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
def alphabet : List Slot := [none,some 0,some 1,some 2]

theorem contains : ∀ u : Slot, u∈alphabet := by
  have h : ∀ a : Letter, some a∈alphabet := by decide
  intro u
  cases u with
  | none => exact List.mem_cons_self
  | some a => exact h a

theorem mem (W : List Slot) : W∈words alphabet W.length := by
  induction W with
  | nil => exact List.mem_cons_self
  | cons u W ih =>
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨u,contains u,List.mem_map.mpr ⟨W,ih,rfl⟩⟩

theorem key (I : List α) (w : Code ι α) (e : ι×ι) :
    word I w e∈words alphabet I.length := by
  simpa only [word,List.length_map] using mem (word I w e)

theorem lower [DecidableEq β] {S : List β} {b : β} (m : b∈S) (p : 0≤a) :
    a≤tot S (fun j => if b=j then a else 0) := by
  induction S with
  | nil => cases m
  | cons i S ih =>
    rw [SorrelSum.cons]
    by_cases h : b=i
    · rw [ite_eq_left h]
      have t := SorrelSum.nonneg (L:=S) (f:=fun j => if b=j then a else 0)
        (fun _ _ => by split; exact p; exact Rat.le_refl)
      simpa only [Rat.add_zero] using Rat.add_le_add_left (c:=a) |>.mpr t
    rw [ite_eq_right h,Rat.zero_add]
    exact ih ((List.mem_cons.mp m).resolve_left h)

end Ternary.SorrelDoubleton
