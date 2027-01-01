import Ternary.SorrelSumLinear

/-! Signed comparisons and a single specified index. -/
namespace Ternary.SorrelSum
open Cycle Lift
set_option maxHeartbeats 13730000
set_option maxRecDepth 13736

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
theorem mono {L : List ι} {f g : ι → Rat}
    (p : ∀ x∈L, f x≤g x) : tot L f≤tot L g := by
  induction L with
  | nil => exact Rat.le_refl
  | cons x L ih =>
    exact addLe (p x List.mem_cons_self)
      (ih (fun _ h => p _ (List.mem_cons_of_mem _ h)))

theorem nonneg {L : List ι} {f : ι → Rat}
    (p : ∀ x∈L, 0≤f x) : 0≤tot L f := by
  rw [←zero L]
  exact mono p

theorem signed {L : List ι} {f g : ι → Rat}
    (p : ∀ x∈L, Bound (f x) (g x)) : Bound (tot L f) (tot L g) := by
  induction L with
  | nil => exact Bound.zero
  | cons x L ih =>
    exact (p x List.mem_cons_self).add
      (ih (fun _ h => p _ (List.mem_cons_of_mem _ h)))

theorem cap {L : List ι} {f : ι → Rat} (p : ∀ x∈L, f x≤a) :
    tot L f≤L.length*a := by
  rw [←constant L a]
  exact mono p

theorem unit {L : List ι} {f : ι → Rat} (p : ∀ x∈L, Bound (f x) 1) :
    Bound (tot L f) L.length := by
  simpa only [constant,Rat.mul_one] using
    signed (L:=L) (f:=f) (g:=fun _ => 1) p

theorem single [DecidableEq ι] {L : List ι} (d : L.Nodup) {i : ι}
    (m : i∈L) (f : ι → Rat) : tot L (fun j => if j=i then f j else 0)=f i := by
  induction L with
  | nil => cases m
  | cons j L ih =>
    rw [cons]
    rcases List.nodup_cons.mp d with ⟨u,v⟩
    by_cases h : j=i
    · subst j
      rw [ite_eq_left rfl,same (g:=fun _ => 0),zero,Rat.add_zero]
      intro y e
      exact ite_eq_right (show y≠i from fun a => u (a ▸ e))
    rw [ite_eq_right h,Rat.zero_add]
    exact ih v ((List.mem_cons.mp m).resolve_left (Ne.symm h))

end Ternary.SorrelSum
