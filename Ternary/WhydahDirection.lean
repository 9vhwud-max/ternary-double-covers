import Ternary.WhydahCross

/-! Negative nets and unfunded positive nets require different witnesses. -/
namespace Ternary.Whydah
open Lower Chart
set_option maxHeartbeats 5120000
set_option maxRecDepth 5126

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle
open Canopybird
open Graywing

theorem dir_sign (h : amount q r a ≠ 0) :
    (jumps q r a.1 = 0 → anchor q r a = 1 ∧ 0 < amount q r a) ∧
    (jumps q r a.1 = 1 → amount q r a < 0) := by
  have h0 : scalar q r a.1 ≠ 0 := fun e => h (by rw [amount,e,Int.mul_zero])
  have hp : 0 < price a := by unfold price; split <;> decide
  obtain ⟨u,v⟩ := start q r a.1 h0
  exact ⟨fun e => ⟨(u e).1,Int.mul_pos hp (u e).2⟩,
    fun e => Int.mul_neg_of_pos_of_neg hp (v e)⟩

theorem deficit {c : Box (left q)} (h : net L q r c < 0) :
    ∃ a ∈ L, key q a = c ∧ amount q r a < 0 ∧
      anchor q r a = 0 ∧ 1 ≤ jumps q r a.1 := by
  obtain ⟨a,ha,e,t⟩ := negative_member h
  have hb : anchor q r a = 0 := by
    rcases binary q (base r a.1) with u|u
    · exact u
    have := anchored (a:=a) (r:=r) (q:=q) u
    omega
  refine ⟨a,ha,e,t,hb,?_⟩
  have g := dir_sign (q:=q) (r:=r) (a:=a) (Int.ne_of_lt t)
  exact Nat.one_le_iff_ne_zero.mpr (fun x => by have := (g.1 x).1; omega)

theorem windfall {c : Box (left q)}
    (h : paid L q r c < pos (net L q r c)) :
    ∃ a ∈ L, key q a = c ∧ 0 < amount q r a ∧
      anchor q r a = 0 ∧ 2 ≤ jumps q r a.1 := by
  unfold pos at h
  split at h
  · next hpos =>
      obtain ⟨a,ha,e,t⟩ := positive_member hpos
      have hp : paid L q r c = 0 := by omega
      have hb : anchor q r a = 0 := unfunded hp ha e
      refine ⟨a,ha,e,t,hb,?_⟩
      have g := dir_sign (q:=q) (r:=r) (a:=a) (Int.ne_of_gt t)
      have he : jumps q r a.1 ≠ 0 := fun x => by have := (g.1 x).1; omega
      have hf : jumps q r a.1 ≠ 1 := fun x => by have := g.2 x; omega
      omega
  omega

end Ternary.Whydah
