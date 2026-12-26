import Ternary.PloverPacket

/-! A rational tail estimate valid for every choice of the noise parameter. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096


private theorem grow (z k : Nat) : (z+k)*z^k ≤ z*(z+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := Nat.mul_le_mul_right (z+1) ih
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

private theorem reserve (a k : Nat) (ha : 0<a) :
    (k+1)^2*fogMass a^k ≤ (2*a+5)^2*cubeMass a^k := by
  let z := 2*a+5
  have ht : (z+1)^2*fogMass a ≤ z^2*cubeMass a := by
    unfold z fogMass cubeMass
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ha
    grind
  have hz := Nat.pow_le_pow_left ht k
  have sw (x : Nat) : (x^2)^k=(x^k)^2 := by rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  simp only [Nat.mul_pow, sw] at hz
  have hx := Nat.pow_le_pow_left (grow z k) 2
  simp only [Nat.mul_pow] at hx
  have hz' : 0 < (z^k)^2 := Nat.pow_pos (Nat.pow_pos (by unfold z; omega))
  have := Nat.mul_le_mul_right (fogMass a^k) hx
  have := Nat.mul_le_mul_left (z^2) hz
  have hh := Nat.mul_le_mul_right ((z^k)^2*fogMass a^k) (Nat.pow_le_pow_left (show k+1≤z+k by unfold z; omega) 2)
  apply Nat.le_of_mul_le_mul_left _ hz'
  change (z^k)^2*((k+1)^2*fogMass a^k) ≤ (z^k)^2*(z^2*cubeMass a^k)
  grind

def excess (a r t : Nat) := (2*a+1)*t - (a+1)*r

/-- A quadratic tail bound with no logarithms or asymptotic notation. -/
theorem tangent (a s t : Nat) :
    fogMass a^(s+t) * (excess a (s+t) t)^2 ≤
      (scale a)^2 * (fixedMass a^s * cubeMass a^t) := by
  by_cases ha : a = 0
  · subst a; simp [excess, scale]
  by_cases hz : (2*a+1)*t ≤ (a+1)*(s+t)
  · simp [excess,Nat.sub_eq_zero_of_le hz]
  have ht : s≤t := by
    apply Nat.le_of_not_gt; intro h
    have := Nat.mul_le_mul_left a (show t≤s by omega)
    grind
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨l,hl,hp⟩ := packets a s m (by grind)
  have hg : excess a (s+(s+m)) (s+m) ≤ a*(l+1) := by
    unfold excess
    exact Nat.sub_le_iff_le_add.mpr (by grind)
  have hu := Nat.pow_le_pow_left hg 2
  rw [Nat.mul_pow] at hu
  have hr := Nat.mul_le_mul_left (a^2) (reserve a l (by omega))
  have hw : excess a (s+(s+m)) (s+m)^2*fogMass a^l ≤ scale a^2*cubeMass a^l := by
    have := Nat.mul_le_mul_right (fogMass a^l) hu
    unfold scale
    rw [Nat.mul_pow]
    grind
  have sw (x : Nat) : (x^2)^s=(x^s)^2 := by rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  rw [Nat.mul_pow,sw] at hp
  have := Nat.mul_le_mul hw hp
  apply Nat.le_of_mul_le_mul_right _
    (show 0<fogMass a^l*cubeMass a^l from Nat.mul_pos (Nat.pow_pos (fog_pos a)) (Nat.pow_pos (cube_pos a)))
  simp only [Nat.pow_add]
  grind

end Ternary.Plover
