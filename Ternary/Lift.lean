import Ternary.Cycle

/-! Taking products with a partition or a double cover of the unused coordinates. -/
namespace Ternary
open Cycle

/-- Existence of a cover of the indicated size, not necessarily minimal. -/
def Realized (d m : Nat) : Prop :=
  ∃ L : List (Box d), Double L ∧ L.length = m

namespace Lift

variable {j r : Nat}

def partition : (n : Nat) → List (Box n)
  | 0 => [()]
  | n+1 => front (.one 2) (partition n) ++ front (.omitOne 2) (partition n)

theorem partition_spec (n : Nat) :
    (partition n).length = 2^n ∧ ∀ x, tally (partition n) x = 1 := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · simp only [partition, List.length_append, len_front, ih.1, Nat.pow_succ]; omega
    · intro x
      simp only [partition, count_join, count_front, ih.2, Side.hit]
      split <;> decide

def splitPoint (r : Nat) : (j : Nat) → Point (r+j) → Point j × Point r
  | 0, x => ((),x)
  | j+1, x => ((x.1, (splitPoint r j x.2).1), (splitPoint r j x.2).2)

def attach (L : List (Box r)) : {j : Nat} → Box j → List (Box (r+j))
  | 0, _ => L
  | _+1, b => front b.1 (attach L b.2)

def tensor (A : List (Box j)) (B : List (Box r)) : List (Box (r+j)) :=
  A.flatMap (attach B)

theorem len_attach (L : List (Box r)) (b : Box j) :
    (attach L b).length = L.length := by
  induction j with
  | zero => rfl
  | succ n ih => rw [attach, len_front, ih]

theorem count_attach (L : List (Box r)) (b : Box j) (x : Point (r+j)) :
    tally (attach L b) x = hit b (splitPoint r j x).1 * tally L (splitPoint r j x).2 := by
  induction j with
  | zero => simp [splitPoint, hit, attach]
  | succ n ih => rw [attach, count_front, ih, hit, splitPoint, Nat.mul_assoc]

theorem len_tensor (A : List (Box j)) (B : List (Box r)) :
    (tensor A B).length = A.length * B.length := by
  induction A with
  | nil => exact (Nat.zero_mul _).symm
  | cons a as ih =>
    change (attach B a ++ tensor as B).length = (as.length + 1) * B.length
    rw [List.length_append, len_attach, ih, Nat.succ_mul, Nat.add_comm]

theorem count_tensor (A : List (Box j)) (B : List (Box r)) (x : Point (r+j)) :
    tally (tensor A B) x =
      tally A (splitPoint r j x).1 * tally B (splitPoint r j x).2 := by
  induction A with
  | nil => exact (Nat.zero_mul _).symm
  | cons a as ih =>
    change tally (attach B a ++ tensor as B) x =
      (hit a (splitPoint r j x).1 + tally as (splitPoint r j x).1) *
      tally B (splitPoint r j x).2
    rw [count_join, count_attach, ih, Nat.add_mul]

def build (j : Nat) (L : List (Box r)) : List (Box (r+j)) :=
  tensor (wide j) (partition r) ++ tensor (masks j) L

theorem valid (j : Nat) {L : List (Box r)} (h : Double L) : Double (build j L) := by
  intro x
  rw [build, count_join, count_tensor, count_tensor, (partition_spec r).2, h,
      Nat.mul_one, Nat.mul_comm _ 2, certificate]

theorem size (j : Nat) (L : List (Box r)) :
    (build j L).length = 2*j*2^r + (masks j).length*L.length := by
  rw [build, List.length_append, len_tensor, len_tensor, len_wide, (partition_spec r).1]

end Lift

variable {d m : Nat}

theorem Realized.step (h : Realized d m) (j : Nat) :
    Realized (d+j) (2*j*2^d + (masks j).length*m) := by
  obtain ⟨L, hv, hl⟩ := h
  exact ⟨Lift.build j L, Lift.valid j hv, by rw [Lift.size, hl]⟩

/-- The explicit recurrence, valid on top of any double cover. -/
theorem lift_bound (h : Realized d m) {j : Nat} (hj : 0 < j) :
    Realized (d+j) (2*j*2^d + (2^j + 1 - 2*j)*m) := by
  have hm := len_masks j hj
  rw [show 2^j + 1 - 2*j = (masks j).length by omega]
  exact h.step j

theorem trivial_cover (n : Nat) : Realized n (2*2^n) := by
  refine ⟨Lift.partition n ++ Lift.partition n, ?_, ?_⟩
  · intro x; rw [count_join, (Lift.partition_spec n).2]
  · rw [List.length_append, (Lift.partition_spec n).1, Nat.two_mul]

theorem three_pairs : Realized 1 3 := by
  refine ⟨[(.omitOne 0, ()), (.omitOne 1, ()), (.omitOne 2, ())], ?_, rfl⟩
  intro x
  change (Side.omitOne 0).hit x.1 * 1 + ((Side.omitOne 1).hit x.1 * 1 +
    ((Side.omitOne 2).hit x.1 * 1 + 0)) = 2
  generalize x.1 = a
  revert a
  decide

end Ternary
