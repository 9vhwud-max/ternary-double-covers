import Ternary.WrenletLift

/-! A weighted pigeonhole lemma including a fixed charge. -/
namespace Ternary.Rubythroat
open Cycle Lift
set_option maxHeartbeats 6450000
set_option maxRecDepth 6456

open Maskedowl Harlequin Queenbird Stripehead Wrenlet
variable {α : Type} {d h : Nat}

/-- A class and the total weight in that class. -/
def part (L : List α) (c : α → Nat) (i : Nat) :=
  L.filter (fun x => decide (c x = i))

def mass (L : List α) (w : α → Nat) := (L.map w).sum

def below (L : List α) (c w : α → Nat) (i : Nat) :=
  mass L (fun x => if c x < i then w x else 0)

theorem split (L : List α) (c w : α → Nat) (i : Nat) :
    below L c w (i+1) = below L c w i + mass (part L c i) w := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold below mass part at *
    by_cases e : c a = i
    · simp [e, ih, Nat.add_assoc, Nat.add_comm]
    · have u : (c a < i+1) = (c a < i) := propext (by omega)
      simp [e,u,ih, Nat.add_assoc]

theorem one (L : List α) : mass L (fun _ => 1) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change 1 + mass L (fun _ => 1) = L.length + 1
    omega

theorem finished (L : List α) (c w : α → Nat) (k : Nat)
    (b : ∀ x∈L, c x < k) : below L c w k = mass L w := by
  unfold below mass
  congr 1
  exact List.map_congr_left (fun a ha => ite_eq_left (b a ha))

theorem pool (L : List α) (c w : α → Nat) (k p q t : Nat)
    (a : ∀ i, i < k → p * mass (part L c i) w < q * (part L c i).length + t) :
    p * below L c w k + k ≤ q * below L c (fun _ => 1) k + k*t := by
  induction k with
  | zero =>
    have z : ∀ g : α → Nat, below L c g 0 = 0 := by
      intro g
      clear a
      induction L with
      | nil => rfl
      | cons x L ih =>
        change (if c x < 0 then g x else 0) + below L c g 0 = 0
        simp [ih]
    simp [z]
  | succ k ih =>
    have u := ih fun i hi => a i (by omega)
    have v := a k (by omega)
    rw [split,split,one,Nat.mul_add,Nat.mul_add q,Nat.succ_mul k t]
    omega

theorem choose_class (L : List α) (c w : α → Nat) (k p q t : Nat) (e : 0 < k)
    (b : ∀ x∈L, c x < k) (a : q * L.length + k*t ≤ p * mass L w) :
    ∃ i, i < k ∧ q * (part L c i).length + t ≤ p * mass (part L c i) w := by
  apply Classical.byContradiction
  intro f
  have v := pool L c w k p q t (fun i u => Nat.lt_of_not_le (fun h => f ⟨i,u,h⟩))
  rw [finished L c w k b,finished L c _ k b,one] at v
  omega

end Ternary.Rubythroat
