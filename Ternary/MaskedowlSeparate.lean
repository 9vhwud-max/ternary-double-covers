import Ternary.MaskedowlNode

/-! No repetition in a product of disjoint resources. -/
namespace Ternary.Maskedowl
open Cycle Lift
set_option maxHeartbeats 6390000
set_option maxRecDepth 6396

open Palehead Greyshrike Helmetbird
variable {d t : Nat}

variable {α β : Type}

theorem seam {L R : List α} (a : L.Nodup) (b : R.Nodup)
    (sep : ∀ v ∈ L, v ∈ R → False) : (L++R).Nodup := by
  induction L with
  | nil => simpa
  | cons u L ih =>
    obtain ⟨n,w⟩ := List.nodup_cons.mp a
    rw [List.cons_append,List.nodup_cons]
    refine ⟨?_,ih w (fun x h => sep x (List.mem_cons_of_mem _ h))⟩
    intro e
    rcases List.mem_append.mp e with e|e
    · exact n e
    · exact sep u (by simp) e

theorem different {A : List α} {L R : List β} (a : A.Nodup) (l : L.Nodup)
    (r : R.Nodup) : (grid A L R).Nodup := by
  have small (b : α) (i : β) : (grid [b] [i] R).Nodup := by
    induction R with
    | nil => simp [grid]
    | cons x R ih =>
      obtain ⟨n,r⟩ := List.nodup_cons.mp r
      rw [grid_third,List.nodup_cons]
      exact ⟨fun e => n (grid_mem.mp e).2.2,ih r⟩
  have middle (b : α) : (grid [b] L R).Nodup := by
    induction L with
    | nil => simp [grid]
    | cons i L ih =>
      obtain ⟨n,l⟩ := List.nodup_cons.mp l
      rw [grid_second]
      apply seam (small b i) (ih l)
      rintro ⟨c,j,k⟩ u v
      have w := (grid_mem.mp u).2.1
      simp at w
      subst j
      exact n (grid_mem.mp v).2.1
  induction A with
  | nil => simp [grid]
  | cons b A ih =>
    obtain ⟨n,a⟩ := List.nodup_cons.mp a
    rw [grid_first]
    apply seam (middle b) (ih a)
    rintro ⟨c,j,k⟩ u v
    have w := (grid_mem.mp u).1
    simp at w
    subst c
    exact n (grid_mem.mp v).1

end Ternary.Maskedowl
