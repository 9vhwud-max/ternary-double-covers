import Ternary.RazorbillCollapse

/-! Regrouping the two masks by their XOR. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

def plusMask (x y : Mask α) : Mask α := fun i => Bool.xor (x i) (y i)

def empty (α : Type) : Mask α := fun _ => false

theorem plus_twice (x y : Mask α) : plusMask x (plusMask x y) = y := by
  funext i
  simp [plusMask]

theorem plus_right (x : Mask α) : plusMask x (empty α) = x := by
  funext i
  simp [plusMask,empty]

theorem plus_left (x : Mask α) : plusMask (empty α) x = x := by
  funext i
  simp [plusMask,empty]

theorem Base.translate (D : Base α) (x : Mask α) (f : Mask α → Bool) :
    parity D.bits f = parity D.bits (fun y => f (plusMask x y)) := by
  have nd : (D.bits.map (plusMask x)).Nodup := distinct_map D.simple (by
    intro a _ b _ h
    simpa [plus_twice] using congrArg (plusMask x) h)
  have hp : (D.bits.map (plusMask x)).Perm D.bits := by
    apply (List.perm_ext_iff_of_nodup nd D.simple).mpr
    intro y
    exact ⟨fun _ => D.complete y,fun _ =>
      List.mem_map.mpr ⟨_,D.complete (plusMask x y),plus_twice x y⟩⟩
  exact ((parity_map _ _ _).symm.trans (parity_perm hp f)).symm

theorem commute (A : List α) (B : List β) (f : α → β → Bool) :
    parity A (fun a => parity B (f a)) = parity B (fun b => parity A (fun a => f a b)) := by
  induction A with
  | nil => exact (parity_off B (fun _ _ => rfl)).symm
  | cons a A ih => simp only [parity,parity_xor,ih]

theorem Base.regroup (D : Base α) (f : Pairing α → Bool) :
    D.sigma f = parity D.bits (fun J =>
        parity D.bits (fun z => f (z,plusMask z J))) := by
  rw [← commute D.bits D.bits (fun z J => f (z,plusMask z J))]
  exact parity_congr D.bits (fun z _ => D.translate z _)

theorem flow_zero (D : Base α) (T : α → α → Bool) (i : α) :
    flow D T (empty α) i = false := by
  apply parity_off
  intro j _
  simp [empty]

theorem flow_plus (D : Base α) (T : α → α → Bool) (x y : Mask α) (i : α) :
    flow D T (plusMask x y) i = Bool.xor (flow D T x i) (flow D T y i) := by
  unfold flow
  rw [← parity_xor]
  apply parity_congr
  intro j _
  unfold plusMask
  cases T j i <;> simp

end Ternary.Razorbill
