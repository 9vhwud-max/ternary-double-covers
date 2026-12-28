import Ternary.FruitcrowSum

/-! Fixed singleton positions have no cost in a prescribed letter projection. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

def fullStar : (d : Nat) → Window d
  | 0 => ()
  | d+1 => (none,fullStar d)

def flatTail : {d : Nat} → Pattern d → Bool
  | 0, _ => true
  | _+1, s => !s.1 && flatTail s.2

theorem fixed_sum {v} (h : Single L v) (z : Pattern (d+1)) :
    sumAt z (firstBit L)=sumAt z.2 (firstBit (Row L)) := by
  have t (u) : cut (firstBit L) u=(fun w => overlap u (.one v)*total (Row L) (vol w)%2) := by
    funext w
    exact congrArg low (single_sum h u w)
  rw [sumAt];split
  · rcases show v=0 ∨ v=1 ∨ v=2 by omega with rfl|rfl|rfl <;>
      simp [t,overlap,Side.hit,sum_unit] <;> rfl
  rw [t,(by decide : ∀ v, overlap none (.one v)=1) v]
  simp only [Nat.one_mul];rfl

theorem flat_test {s : Pattern d} (h : fits A s) (e : flatTail s=true) (z : Pattern d) :
    sumAt z (firstBit A)=firstBit A (fullStar d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fits] at h
    simp only [flatTail,Bool.and_eq_true,Bool.not_eq_true'] at e
    have a := h.1
    rw [ite_eq_right (by simp [e.1])] at a
    obtain ⟨v,t⟩ := a
    rw [fixed_sum t,ih h.2 e.2,fullStar]
    have q := single_sum t none (fullStar d)
    rw [(by decide : ∀ v, overlap none (.one v)=1) v,Nat.one_mul] at q
    exact congrArg low q.symm

def cap : {d : Nat} → Pattern d → Pattern d → Nat
  | 0, _, _ => 1
  | _+1, s,z => if !s.1 then cap s.2 z.2 else
      if !z.1 then 0 else if flatTail s.2 then 2 else 3*cap s.2 z.2

end Ternary.Fruitcrow
