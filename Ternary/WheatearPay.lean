import Ternary.WheatearLoss

/-! Four simultaneous estimates pay the entire excess. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

theorem savings {m k c T R D : Nat} (s : Cases m k c)
    (r : (4≤m ∧ m≤7) → 2≤k →
      Waxwing.gift m k*T≤2^(m-k)*R ∨ T*peak m≤D+T*lowerPeak m) :
    T*c≤415*T+16*R+D := by
  rcases s with h|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · have := Nat.mul_le_mul_left T h;rw [Nat.mul_comm T 415] at this;omega
  · have q := r (by decide) (by decide)
    change 2*T≤4*R ∨ T*48≤D+T*40 at q
    have := Nat.mul_le_mul_left T h
    rw [Nat.mul_comm T 419] at this
    rw [Nat.mul_comm T 48,Nat.mul_comm T 40] at q
    omega
  · have q := r (by decide) (by decide)
    change 2*T≤8*R ∨ T*64≤D+T*56 at q
    have := Nat.mul_le_mul_left T h
    rw [Nat.mul_comm T 416] at this
    rw [Nat.mul_comm T 64,Nat.mul_comm T 56] at q
    omega
  · have q := r (by decide) (by decide)
    change 5*T≤8*R ∨ T*84≤D+T*74 at q
    have := Nat.mul_le_mul_left T h
    rw [Nat.mul_comm T 424] at this
    rw [Nat.mul_comm T 84,Nat.mul_comm T 74] at q
    omega
  · have q := r (by decide) (by decide)
    change 5*T≤16*R ∨ T*100≤D+T*92 at q
    have := Nat.mul_le_mul_left T h
    rw [Nat.mul_comm T 420] at this
    rw [Nat.mul_comm T 100,Nat.mul_comm T 92] at q
    omega

end Ternary.Wheatear
