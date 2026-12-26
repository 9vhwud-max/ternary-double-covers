import Ternary.WarblerTest

/-! Choose the tilting powers from the actual shortfalls. -/
namespace Ternary.Warbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def loss (m : Nat) (x : Nat → Nat) (i : Nat) := m - 2*x i
def sqLoss (A : List Nat) (m : Nat) (x : Nat → Nat) := energy A (loss m x)
def amplify (s m : Nat) (x : Nat → Nat) (i : Nat) := s*m*loss m x i

theorem amplification (s m : Nat) (x : Nat → Nat) (A : List Nat) :
    m*(s*sqLoss A m x) + 2*total A (fun i => amplify s m x i * x i) =
      m*total A (amplify s m x) := by
  induction A with
  | nil => simp [sqLoss,energy]
  | cons i A ih =>
    have line : loss m x i * loss m x i + 2*(loss m x i * x i) =
        m * loss m x i := by
      by_cases e : 2*x i ≤ m
      · have y : loss m x i + 2*x i = m := Nat.sub_add_cancel e
        have y' := congrArg ((loss m x i)*·) y
        grind
      · have y : loss m x i = 0 := Nat.sub_eq_zero_of_le (by omega)
        simp [y]
    have q := congrArg ((s*m)*·) line
    simp only [sqLoss,energy,total_cons,amplify] at ih ⊢
    grind

theorem amplified_energy (s m : Nat) (x : Nat → Nat) (A : List Nat) :
    energy A (amplify s m x) = s*(m*m)*(s*sqLoss A m x) := by
  induction A with
  | nil => simp [sqLoss,energy]
  | cons i A ih =>
    simp only [sqLoss,energy,amplify,total_cons] at ih ⊢
    grind

theorem scaled_test (t : Twice L) (ha : a ∈ L) (h : matchesAt r a.1 = 0)
    (u : units a = 1) {s : Nat} (ps : 0 < s) :
    let m := 2^(bridges r a.1)
    let q := s*(m*m)
    let z := sqLoss (axes r a.1) m (flow L r a.1)
    (q+1)^(s*z) ≤ 4*q^(s*z) := by
  let m := 2^(bridges r a.1)
  have hm : 0 < m := Nat.pow_pos (by decide)
  exact test t ha h u (amplify s m (flow L r a.1))
    (Nat.mul_pos ps (Nat.mul_pos hm hm))
    (Nat.le_of_eq (amplification _ _ _ _)) (amplified_energy _ _ _ _)

end Ternary.Warbler
