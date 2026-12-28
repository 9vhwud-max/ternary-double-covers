import Ternary.WaxwingRebate

/-! Relate the exact saving to all the external partners. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

theorem total_cat {α : Type} (U V : List α) (f : α → Nat) :
    total (U++V) f=total U f+total V f := by simp [total]

theorem bill_cross (P B : List (Box d)) :
    total P (fun x => total B (link x)) =
      census 1 1 (fun w => total P (mark w)*total B (mark w)) := by
  induction P with
  | nil =>
    change 0=census 1 1 (fun w => 0*total B (mark w))
    simp only [Nat.zero_mul]
    rw [census_const,Nat.zero_mul]
  | cons a P ih =>
    rw [total_cons,ih]
    simp only [total_cons,Nat.add_mul,census_add,sum_link]

theorem rebate_cross (h : Panel (P++B)) (p : Twice (P++B)) :
    rebate P+total P (fun x => total B (link x))=2^d*P.length := by
  rw [bill_cross,rebate,←census_add,←Active.census_count]
  apply congrArg (census 1 1)
  funext w
  change total P (mark w)-total P (mark w)%2+
    total P (mark w)*total B (mark w)=total P (mark w)
  by_cases e : total P (mark w)=0
  · rw [e];simp
  have m : ∃ b∈P, mark w b=1 := by
    apply Classical.byContradiction;intro no
    have k := total_le P (mark w) (fun _ => 0) (fun b r => by
      have v : mark w b≠1 := fun u => no ⟨b,r,u⟩
      unfold mark at *;omega)
    rw [total_const,Nat.zero_mul] at k;omega
  obtain ⟨b,r,u⟩ := m
  have y := count_eq h p (List.mem_append_left _ r) u
  rw [total_cat] at y
  rcases show total P (mark w)=1 ∨ total P (mark w)=2 by omega with f|f <;>
    rw [f] <;> omega

end Ternary.Waxwing
