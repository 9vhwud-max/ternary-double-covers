import Ternary.NightjarStrict

/-! Two-coordinate flips and integer sums. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem axis_away {β : Type} (m : Word β d) (i j : Fin d) (v : β) (h : i ≠ j) :
    axis (put m i v) j = axis m j := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · rfl
    · rfl
    · exact ih m.2 _ _ (fun e => h (congrArg Fin.succ e))

theorem put_swap {β : Type} (m : Word β d) (i j : Fin d) (v w : β) (h : i ≠ j) :
    put (put m i v) j w = put (put m j w) i v := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · rfl
    · rfl
    · exact congrArg (fun t : Word β d => (m.1,t))
        (ih m.2 _ _ (fun e => h (congrArg Fin.succ e)))

theorem swap_bits (m : Word Bool d) (i j : Fin d) :
    other (other m i) j = other (other m j) i := by
  by_cases h : i = j
  · rw [h]
  unfold other
  rw [axis_away _ i j _ h,axis_away _ j i _ (Ne.symm h),put_swap _ i j _ _ h]

theorem away_bit (m : Word Bool d) (h : i ≠ j) :
    axis (other m i) j = axis m j := axis_away m _ _ _ h

theorem pop_off (m : Word Bool d) (h : axis m i = true) :
    pop m = pop (other m i) + 1 := by
  have e := toggle m i
  have b := (toggle (other m i) i).2.2.2 (by rw [e.1,h];rfl)
  rw [e.2.1] at b
  exact b

theorem parity (m : Word Bool d) (i : Fin d) : pop m % 2 + pop (other m i) % 2 = 1 := by
  cases e : axis m i with
  | true => rw [pop_off m e];omega
  | false => rw [(toggle m i).2.2.2 e];omega

theorem z_eq {f g : α → Int} {A : List α} (h : ∀ a ∈ A, f a = g a) :
    zsum A f = zsum A g :=
  Int.le_antisymm (zsum_le (fun a b => Int.le_of_eq (h a b)))
    (zsum_le (fun a b => Int.le_of_eq (h a b).symm))

theorem z_zero {f : α → Int} {A : List α} (h : ∀ a ∈ A, f a = 0) :
    zsum A f = 0 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [zsum_cons,h _ List.mem_cons_self,ih (fun x t => h x (List.mem_cons_of_mem a t)),
      Int.zero_add]

theorem z_scale (A : List α) (c : Int) (f : α → Int) :
    zsum A (fun a => c * f a) = c * zsum A f := by
  induction A with
  | nil => exact (Int.mul_zero c).symm
  | cons a A ih => rw [zsum_cons,ih,zsum_cons,Int.mul_add]

theorem z_diff (A : List α) (f g : α → Int) :
    zsum A (fun a => f a - g a) = zsum A f - zsum A g := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [zsum_cons,ih,zsum_cons,zsum_cons];omega

end Ternary.Owlet
