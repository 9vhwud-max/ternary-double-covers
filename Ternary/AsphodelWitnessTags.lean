import Ternary.AsphodelWitnessSlots

/-! A receipt distinguishes its two marking occurrences. -/
namespace Ternary.AsphodelWitness
open Cycle Lift
set_option maxHeartbeats 15420000
set_option maxRecDepth 15426

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
theorem two_omissions (h : Double L) (d0 : tick L v i=1)
    (s : units L v=[b,e]) : omission (axis b i) ≠ omission (axis e i) := by
  have n : countAt L v=2 := by simp [countAt,s]
  have g := endpoint_distinct h n i
  rw [tick_live d0,s] at g
  exact incompatible _ _ g

theorem mate {α : Type} (S : List α) (h : S.length=2)
    {b : α} (hb : b∈S) : ∃ e, S=[b,e] ∨ S=[e,b] := by
  obtain ⟨a,c,rfl⟩ := two_slots h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · exact ⟨c,.inl rfl⟩
  exact ⟨a,.inr rfl⟩

end Ternary.AsphodelWitness
