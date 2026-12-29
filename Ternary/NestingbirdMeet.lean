import Ternary.QueleaClosed

/-! Partial projections and full signed Boolean supports. -/
namespace Ternary.Nestingbird
open Lower Chart
set_option maxHeartbeats 5140000
set_option maxRecDepth 5146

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
open Whydah
open Quelea

theorem activity (q : Panel d) (r : Point d) (b : Box d) :
    scalar q r b ≠ 0 ↔
    ∃ m, inside q m = 1 ∧ raw r b m ≠ 0 := by
  induction q with
  | endp => exact ⟨fun _ => ⟨(),rfl,by exact (by decide : (1:Int) ≠ 0)⟩,fun _ => by exact (by decide : (1:Int) ≠ 0)⟩
  | keep q ih =>
    constructor
    · intro g
      obtain ⟨u,hu,hw⟩ := (ih r.2 b.2).mp g
      let t := decide (b.1.hit r.1 = 0)
      have hv : cell r.1 b.1 t ≠ 0 := by
        have hn (s : Side) (v : Fin 3) : cell v s (decide (s.hit v = 0)) ≠ 0 := by
          cases s <;> rename_i x <;> revert x v <;> decide
        exact hn _ _
      exact ⟨(t,u),hu,Int.mul_ne_zero hv hw⟩
    rintro ⟨m,hm,hw⟩
    apply (ih r.2 b.2).mpr
    refine ⟨m.2,hm,fun e => hw ?_⟩
    rw [raw_cons,e,Int.mul_zero]
  | fix t q ih =>
    constructor
    · intro h
      rw [scalar] at h
      have ht : cell r.1 b.1 t ≠ 0 := fun e => h (by rw [e,Int.zero_mul])
      have hb : scalar q r.2 b.2 ≠ 0 := fun e => h (by rw [e,Int.mul_zero])
      obtain ⟨u,hu,hw⟩ := (ih r.2 b.2).mp hb
      refine ⟨(t,u),?_,Int.mul_ne_zero ht hw⟩
      exact (ite_eq_left rfl).trans hu
    rintro ⟨m,hm,hw⟩
    rw [inside] at hm
    split at hm
    · next e =>
        have hu : raw r.2 b.2 m.2 ≠ 0 := fun w => hw (by rw [raw_cons,w,Int.mul_zero])
        have ht : cell r.1 b.1 m.1 ≠ 0 := fun w => hw (by rw [raw_cons,w,Int.zero_mul])
        rw [scalar,← e]
        exact Int.mul_ne_zero ht ((ih r.2 b.2).mpr ⟨m.2,hm,hu⟩)
    contradiction

theorem touches (q : Panel d) (r : Point d) (a : Item d) :
    amount q r a ≠ 0 ↔
    ∃ m, inside q m = 1 ∧ bid r m a ≠ 0 := by
  have e (z : Int) : price a * z ≠ 0 ↔ z ≠ 0 := by
    have hp : price a ≠ 0 := by unfold price;split <;> decide
    exact ⟨fun h he => h (by rw [he,Int.mul_zero]),Int.mul_ne_zero hp⟩
  simp only [amount,bid,e,activity]

end Ternary.Nestingbird
