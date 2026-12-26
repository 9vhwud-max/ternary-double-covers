import Ternary.ShrikeBound

/-! An integral comparison of the two product kernels. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def fogMass (a : Nat) := a*a+a+1
def cubeMass (a : Nat) := (a+1)^2
def fixedMass (a : Nat) := a*a+1
def scale (a : Nat) := a*(2*a+5)

theorem fog_pos (a : Nat) : 0 < fogMass a := by unfold fogMass; omega
theorem cube_pos (a : Nat) : 0 < cubeMass a := Nat.pow_pos (by omega)
theorem scale_pos {a : Nat} (ha : 0 < a) : 0 < scale a := Nat.mul_pos ha (by omega)

private theorem geom (u w n : Nat) :
    (u+w)^n * (u+w) ≤ u^n*(u+w) + n*w*(u+w)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.mul_le_mul_right (u+w) ih
    have := Nat.mul_le_mul_right (w*(u+w))
      (Nat.pow_le_pow_left (Nat.le_add_right u w) n)
    rw [Nat.pow_succ,Nat.pow_succ]
    grind

/-- One extra differing direction pays for at most a equal/different pairs. -/
theorem packet (a n : Nat) (hn : n ≤ a) :
    (fogMass a ^ 2)^n * fogMass a ≤ (fixedMass a*cubeMass a)^n * cubeMass a := by
  let f := fogMass a
  let h := cubeMass a
  let p := fixedMass a*cubeMass a
  have hp : p+a^2 = f^2 := by unfold p f fixedMass fogMass cubeMass; grind
  have he : h=f+a := by unfold h f cubeMass fogMass; grind
  have hk : n*a^2*h ≤ a*f^2 := by
    apply Nat.le_trans (Nat.mul_le_mul_right h (Nat.mul_le_mul_right (a^2) hn))
    unfold h f cubeMass fogMass; grind
  have hb := geom p (a^2) n
  rw [hp] at hb
  apply Nat.le_of_mul_le_mul_right _ (show 0<f^2 from Nat.pow_pos (fog_pos a))
  change (f^2)^n*f*f^2 ≤ p^n*h*f^2
  have := Nat.mul_le_mul_right h hb
  have := Nat.mul_le_mul_left ((f^2)^n) hk
  rw [he] at *
  grind

/-- Distribute the equal/different pairs and keep all unused gains. -/
theorem packets (a s m : Nat) (hs : s ≤ a*m) :
    ∃ l, a*m ≤ s+a*(l+1) ∧
    (fogMass a ^ 2)^s * fogMass a^m * cubeMass a^l ≤
      (fixedMass a*cubeMass a)^s * cubeMass a^m * fogMass a^l := by
  induction m generalizing s with
  | zero =>
    have : s=0 := by simpa using hs
    subst s
    exact ⟨0,by simp,by simp⟩
  | succ m ih =>
    by_cases h : a≤s
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨l,g,hp⟩ := ih z (by rw [Nat.mul_succ] at hs; omega)
      refine ⟨l,by rw [Nat.mul_succ]; omega,?_⟩
      have := Nat.mul_le_mul (packet a a (Nat.le_refl _)) hp
      rw [Nat.pow_add,Nat.pow_add,Nat.pow_succ,Nat.pow_succ]
      grind
    · refine ⟨m,by omega,?_⟩
      have := Nat.mul_le_mul_right (fogMass a ^ m * cubeMass a ^ m) (packet a s (by omega))
      rw [Nat.pow_succ,Nat.pow_succ]
      grind

end Ternary.Plover
