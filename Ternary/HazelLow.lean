import Ternary.HazelSquare

/-! The three rank-two price ranges outside the two extremal low profiles. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def Bands (d a b c : Nat) : Prop :=
  18 ≤ 3*a + 2*b ∨
  (3*a + 2*b = 10 ∧ 2 ≤ b ∧ 2*(d-2) ≤ c) ∨
  (3*a + 2*b = 14 ∧ 4 ≤ b ∧ d-4 ≤ c) ∨
  (3*a + 2*b = 14 ∧ 1 ≤ b ∧ d-1 ≤ c)

theorem base_price (h : Double L) :
    6 ≤ 3*C L 0 + 2*C L 1 := by
  have q := low_mod h
  by_cases z : C L 0 = 0
  · obtain ⟨i,hi⟩ := find_odd (Xi L) (by rw [sum_Xi]; omega)
    have r := Xi_no_one h z i
    have p := sumI_ge (Xi L) i
    rw [sum_Xi] at p; omega
  omega

theorem bands (h : Double L) :
    (C L 0 = 0 ∧ C L 1 = 3) ∨ (C L 0 = 2 ∧ C L 1 = 0) ∨
      Bands d (C L 0) (C L 1) (C L 2) := by
  have m := low_mod h
  have p := base_price h
  have t := Myrtle.partition L
  have e := axis_upper L
  have r : C L 0 = 0 → 2*axes L ≤ C L 1 := blank_half h
  have u : 3*C L 0 + 2*C L 1 = 10 → 2*(d-2) ≤ C L 2 := by
    intro lo
    have q := sparse h (m:=2) (by decide) (by omega)
    by_cases z : C L 0 = 0
    · have := r z; omega
    omega
  have v : 3*C L 0 + 2*C L 1 = 14 →
      (4 ≤ C L 1 ∧ d-4 ≤ C L 2) ∨ (1 ≤ C L 1 ∧ d-1 ≤ C L 2) := by
    intro lo
    have q := sparse h (m:=1) (by decide) (by omega)
    by_cases z : C L 0 = 0
    · have := r z; omega
    omega
  unfold Bands
  omega

def rate (n l : Nat) := 10*n + 5 + l
def red (n l : Nat) := n*(17*n + 8 + 2*l)
def blue (n l : Nat) := 32*n + 18 + 4*l
def green (n l : Nat) := 92*n + 68 + 12*l

theorem short10 (n l : Nat) (h : 5 ≤ n) :
    8*red n l ≤ 4*blue n l + green n l*(2*(n-2)) := by
  let r := n-5
  rw [show n = r+5 by unfold r; omega,show r+5-2=r+3 by omega]
  have e : 4*blue (r+5) l + green (r+5) l*(2*(r+3)) =
      8*red (r+5) l + (48*r*r + 312*r + 160 + 8*l*r + 8*l) := by
    unfold red blue green
    grind
  rw [e]; omega

end Ternary.Hazel
