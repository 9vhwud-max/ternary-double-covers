import Ternary.MurreCost
import Ternary.GannetCoherent

/-! Splitting off a positive occurrence in signed probes, including at repeated boxes. -/
namespace Ternary.Nightjar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i : Fin d}
variable {a : Item d} {L : List (Item d)} {α : Type}

/-- Remove one occurrence, without any assumption on distinctness. -/
def Drop (A : List α) (a : α) (B : List α) :=
  (∀ f : α → Nat, total A f = f a + total B f) ∧
  (∀ f : α → Int, zsum A f = f a + zsum B f)

theorem take_one {A : List α} {b : α} (h : b ∈ A) : ∃ B, Drop A b B := by
  induction A with
  | nil => cases h
  | cons a A ih =>
    rcases List.mem_cons.mp h with e|e
    · subst b
      exact ⟨A,total_cons _ _,zsum_cons _ _⟩
    obtain ⟨B,y,z⟩ := ih e
    refine ⟨a::B,?_,?_⟩
    · intro f; rw [total_cons,y f,total_cons,Nat.add_left_comm]
    · intro f; rw [zsum_cons,z f,zsum_cons,Int.add_left_comm]

theorem live {A : List α} {f : α → Int} (g : 0 < zsum A f) :
    ∃ a ∈ A, 0 < f a := by
  induction A with
  | nil => exact False.elim ((Int.lt_irrefl 0) g)
  | cons a A ih =>
    rw [zsum_cons] at g
    by_cases e : 0 < f a
    · exact ⟨a,List.mem_cons_self,e⟩
    obtain ⟨b,h,k⟩ := ih (by omega)
    exact ⟨b,List.mem_cons_of_mem a h,k⟩

theorem has_pos {A : List α} {f : α → Int} (g : 0 < zsum A f) :
    1 ≤ total A (fun a => pos (f a)) := by
  obtain ⟨a,h,m⟩ := live g
  have := member_le h (fun b => pos (f b))
  simpa only [show pos (f a) = 1 from ite_eq_left m] using this

theorem nonpos {A : List α} {f : α → Int} (e : total A (fun a => pos (f a)) = 0) :
    zsum A f ≤ 0 := by
  by_cases h : 0 < zsum A f
  · have := has_pos h
    omega
  omega

theorem zeros {A : List α} {f : α → Int} (z : zsum A f = 0)
    (e : total A (fun a => pos (f a)) = 0) (a : α) (m : a ∈ A) : f a = 0 := by
  obtain ⟨B,u,v⟩ := take_one m
  rw [v] at z
  rw [u] at e
  have := nonpos (A := B) (f := f) (by omega)
  unfold pos at e; split at e <;> omega

theorem vanish {A : List α} (f : α → Nat) (h : ∀ a ∈ A, f a = 0) : total A f = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [total_cons,h _ List.mem_cons_self,ih (fun b m => h b (List.mem_cons_of_mem a m)),
      Nat.zero_add]

end Ternary.Nightjar
