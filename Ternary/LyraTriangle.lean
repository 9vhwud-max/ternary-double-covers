import Ternary.LyraTangent

/-! Sharp endpoint theorem for arbitrary natural ranks, without a finite-rank cutoff. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

variable (s : Scheme) {a b c x y z : Nat}

private theorem one (i : 0<x) (h : x≤1) : 24*s.g ≤ pay s 1 x*x := by
  have p := s.admissible 1 x i h
  change 72*s.g*1*(1+1) ≤ pay s 1 x*x*6 at p
  omega

private theorem sorted (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (xa : x≤a) (ya : y≤a) (zb : z≤b) (ab : x+y+z ≤ a+b+1)
    (l : a≤b) (r : b≤c) : 144*s.g ≤ bill s a b c x y z := by
  rcases Nat.eq_or_lt_of_le l with e|lt
  · subst b; exact same s r hx hy hz xa ya zb ab
  have xb := Nat.le_trans xa l
  have yc := Nat.le_trans ya (Nat.le_trans l r)
  have zc := Nat.le_trans zb r
  unfold bill
  by_cases big : 3≤b
  · have k := Nat.le_trans big r
    have u := weak_pay s hx xa
    have v := weak_pay s hy ya
    have t := strong_pay s hx xb big
    have j := strong_pay s hy yc k
    have w := strong_pay s hz zb big
    have n := strong_pay s hz zc k
    apply cancel (e:=6) hx hy hz ab (by decide)
    · grind
    · have h := Nat.mul_le_mul_right s.g r
      grind
    · have h := Nat.mul_le_mul_right s.g (show a+1≤c by omega)
      grind
  have ea : a=1 := by omega
  have eb : b=2 := by omega
  subst a; subst b
  have u := one s hx xa
  have v := one s hy ya
  have t := weak_pay s hx xb
  have j := weak_pay s hy yc
  have w := weak_pay s hz zb
  have n := weak_pay s hz zc
  have h := Nat.mul_le_mul_right s.g r
  apply cancel (e:=4) hx hy hz ab (by decide) <;> grind

private theorem ordered (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (xa : x≤a) (ya : y≤a) (zb : z≤b) (zc : z≤c)
    (ab : x+y+z≤a+b+1) (ac : x+y+z≤a+c+1)
    (l : a≤b) (k : a≤c) : 144*s.g ≤ bill s a b c x y z := by
  rcases Nat.le_total b c with h|h
  · exact sorted s hx hy hz xa ya zb ab l h
  · have := sorted s hy hx hz ya xa zc (by omega) k h
    unfold bill at *; omega

theorem triangle (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xa : x ≤ a) (ya : y ≤ a) (xb : x ≤ b) (zb : z ≤ b) (yc : y ≤ c) (zc : z ≤ c)
    (ab : x+y+z ≤ a+b+1) (ac : x+y+z ≤ a+c+1) (bc : x+y+z ≤ b+c+1) :
    144*s.g ≤ bill s a b c x y z := by
  have : (a≤b ∧ a≤c) ∨ (b≤a ∧ b≤c) ∨ (c≤a ∧ c≤b) := by omega
  rcases this with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ordered s hx hy hz xa ya zb zc ab ac u v
  · have := ordered s hx hz hy xb zb ya yc (by omega) (by omega) u v
    unfold bill at *; omega
  · have := ordered s hy hz hx yc zc xa xb (by omega) (by omega) u v
    unfold bill at *; omega

end Ternary.Lyra
