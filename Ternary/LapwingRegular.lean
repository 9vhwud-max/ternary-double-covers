import Ternary.LapwingBinary

/-! The translate of a nonempty fiber has a canonical counting function. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

/-- Translating the counts by a supported value gives the same
function for every such value. No basis or rank API is needed. -/
def Regular (q : G n → Nat) :=
  ∀ a b, 0 < q a → 0 < q b → ∀ x, q (op x a) = q (op x b)

def Thin (q : G n → Nat) := ∀ b, q b ≤ 1

def rise (q : G n → Nat) (u v b : G n) :=
  q (op b u) + q (op b v)

theorem diagonal (q : G n → Nat) (p : Regular q) (u v a b x : G n)
    (h : 0 < q (op a u)) (k : 0 < q (op b v)) :
    q (op (op x a) u) = q (op (op x b) v) := by
  rw [assoc,assoc]
  exact p _ _ h k x

theorem switch (q : G n → Nat) (p : Regular q) (u v a b x : G n)
    (h : 0 < q (op a u)) (k : 0 < q (op b v)) :
    q (op (op x a) v) = q (op (op x b) u) := by
  have e := diagonal q p u v a b (op (op x u) v) h k
  rw [right_comm (op x u) v a,right_comm x u a,right_comm _ v u,undo,
    right_comm (op x u) v b,undo,right_comm x u b] at e
  exact e

theorem parallel (q : G n → Nat) (p : Regular q) (u v a b x : G n)
    (h : 0 < q (op a u)) (k : 0 < q (op b u)) :
    q (op (op x a) v) = q (op (op x b) v) := by
  have e := diagonal q p u u a b (op (op x v) u) h k
  rw [right_comm (op x v) u a,undo,right_comm (op x v) u b,undo,
    right_comm x v a,right_comm x v b] at e
  exact e

theorem regular_step (q : G n → Nat) (p : Regular q) (u v : G n) :
    Regular (rise q u v) := by
  intro a b h k x
  unfold rise at *
  rcases Nat.add_pos_iff_pos_or_pos.mp h with h|h <;>
    rcases Nat.add_pos_iff_pos_or_pos.mp k with k|k
  · rw [diagonal q p u u a b x h k,parallel q p u v a b x h k]
  · rw [diagonal q p u v a b x h k,switch q p u v a b x h k,Nat.add_comm]
  · rw [diagonal q p v u a b x h k,switch q p v u a b x h k,Nat.add_comm]
  · rw [diagonal q p v v a b x h k,parallel q p v u a b x h k]

theorem regular_atom (n : Nat) : Regular (n := n) atom := by
  intro a b h k x
  rw [atom_eq] at h k
  split at h <;> split at k <;> first | omega | simp_all

end Ternary.Lapwing
