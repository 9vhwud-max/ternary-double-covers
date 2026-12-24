import Ternary.LyraWitness

/-! Coordinatewise necessity and simultaneous rational attainability on every finite horizon. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

theorem necessary {k g : Nat} {f : Nat → Nat} (s : SoundAt k g f) :
    72*g*v k*(v k+1) ≤ f k*den k := by
  by_cases h : k=0
  · subst k
    simp [v]
  have dec := decompose k
  have a : v k ≤ k := by omega
  have lo := Nat.mul_le_mul_right (v k+1) (Nat.div_mul_le_self (f k) (v k))
  have hi := Nat.mul_le_mul_right (v k) (Nat.div_mul_le_self (f k) (v k+1))
  rcases (show rem3 k = 0 ∨ rem3 k = 1 ∨ rem3 k = 2 by omega) with e|e|e
  · have d : den k = 3*v k+3 := by unfold den; omega
    have b := test s a a a (by omega)
    have m := Nat.mul_le_mul_right (v k*(v k+1)) b
    rw [d]; grind
  · have d : den k = 3*v k+2 := by unfold den; omega
    have l : v k+1 ≤ k := by omega
    have b := test s a a l (by omega)
    have m := Nat.mul_le_mul_right (v k*(v k+1)) b
    rw [d]; grind
  · have d : den k = 3*v k+1 := by unfold den; omega
    have l : v k+1 ≤ k := by omega
    have b := test s a l l (by omega)
    have m := Nat.mul_le_mul_right (v k*(v k+1)) b
    rw [d]; grind

def rate (g k : Nat) := 72*g*v k*(v k+1)/den k
def outside (g k : Nat) := 72*g*v k*(v k+1)+k

theorem outside_ok (g k x : Nat) (a : 0<x) (h : x≤k) :
    72*g*v k*(v k+1) ≤ outside g k / x * x * den k := by
  have b := Nat.div_add_mod (outside g k) x
  rw [Nat.mul_comm x] at b
  have m := Nat.mod_lt (outside g k) a
  have p := pos k
  have h₁ : 72*g*v k*(v k+1) ≤ outside g k / x * x := by
    unfold outside at *; omega
  exact Nat.le_trans h₁ (Nat.le_mul_of_pos_right _ p)

private def product (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => product f n * f (n+1)

private theorem positive {f : Nat → Nat} (h : ∀ i, 0<i → 0<f i) (D : Nat) :
    0 < product f D := by
  induction D with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (h _ (by omega))

private theorem factor (f : Nat → Nat) {i D : Nat} (a : 0<i) (h : i≤D) :
    f i ∣ product f D := by
  induction D with
  | zero => omega
  | succ n ih =>
    rw [product]
    by_cases e : i=n+1
    · rw [e]; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

def scale (D : Nat) := product id D * product den D

theorem scale_pos (D : Nat) : 0 < scale D :=
  Nat.mul_pos (positive (fun _ p => p) D) (positive (fun i _ => pos i) D)

private theorem exact_rate {D k x : Nat} (a : 0<x) (b : x≤k) (h : k≤D) :
    rate (scale D) k / x * x * den k = 72*scale D*v k*(v k+1) := by
  obtain ⟨u,e⟩ := factor id a (Nat.le_trans b h)
  obtain ⟨w,z⟩ := factor den (show 0<k by omega) h
  have eq : 72*scale D*v k*(v k+1) = 72*u*w*v k*(v k+1)*x*den k := by
    unfold scale; rw [e,z]; simp only [id]; grind
  unfold rate
  rw [eq,Nat.mul_div_cancel _ (pos k),Nat.mul_div_cancel _ a]

def exactScheme (D : Nat) : Scheme where
  g := scale D
  score k := if k≤D then rate (scale D) k else outside (scale D) k
  admissible k x a b := by
    split
    · next h => exact Nat.le_of_eq (exact_rate a b h).symm
    exact outside_ok _ _ _ a b

theorem attained {D k : Nat} (h : k≤D) :
    (exactScheme D).score k * den k = 72*(exactScheme D).g*v k*(v k+1) := by
  by_cases p : k=0
  · subst k; simp [exactScheme,rate,v]
  have e := exact_rate (x:=1) (by decide) (by omega) h
  simpa [exactScheme,h] using e

end Ternary.Lyra
