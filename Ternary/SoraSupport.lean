import Ternary.SoraStem

/-! Incidence functions for exact two- and three-axis supports. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def pair (i j : Fin d) (b : Box d) :=
  if pairs b = 2 ∧ wide b i = 1 ∧ wide b j = 1 then 1 else 0

def cube (i j k : Fin d) (b : Box d) :=
  if pairs b = 3 ∧ wide b i = 1 ∧ wide b j = 1 ∧ wide b k = 1 then 1 else 0

def count (L : List (Box d)) (i j k : Fin d) := total L (cube i j k)

theorem pair_flip (i j : Fin d) : pair i j = pair j i := by
  funext b; unfold pair; grind

theorem cube12 (i j k : Fin d) : cube i j k = cube j i k := by
  funext b; unfold cube; grind

theorem cube23 (i j k : Fin d) : cube i j k = cube i k j := by
  funext b; unfold cube; grind

theorem cube13 (i j k : Fin d) : cube i j k = cube k j i := by
  funext b; unfold cube; grind

theorem pair_total (L : List (Box d)) (ij : i ≠ j) :
    total L (pair i j) = Xij L i j := by
  unfold Xij
  rw [ite_eq_right ij]
  apply same; intro b _
  change _ = if pairs b = 2 then wide b i * wide b j else 0
  rcases wide_bit b i with a|a <;> rcases wide_bit b j with c|c <;> simp [pair,a,c]

theorem pair_out (ik : i ≠ k) (jk : j ≠ k) (ij : i ≠ j) (e : pair i j b ≠ 0) :
    wide b k = 0 := by
  have := wide3 b ij ik jk
  unfold pair at e; split at e <;> omega

theorem cube_first (e : cube i j k b ≠ 0) : wide b i = 1 := by
  unfold cube at e; split at e <;> omega

theorem cube_second (e : cube i j k b ≠ 0) : wide b j = 1 :=
  cube_first (i := j) (j := i) (k := k) (by rw [cube12]; exact e)

theorem cube_third (e : cube i j k b ≠ 0) : wide b k = 1 :=
  cube_first (i := k) (j := j) (k := i) (by rw [cube13]; exact e)

abbrev miss (b : Box d) (i : Fin d) (v : Z) := 1 - touch b i v

theorem split_hit (b : Box d) (i : Fin d) (v : Z) :
    touch b i v + miss b i v = 1 := by
  have := hit_bit b i v; unfold miss; omega

theorem miss_sum (b : Box d) (i : Fin d) (h : wide b i = 1) :
    sum3 (miss b i) = 1 := by
  have t : sum3 (touch b i) = 1 + wide b i := side_mass (axis b i)
  have := split_hit b i 0; have := split_hit b i 1; have := split_hit b i 2
  unfold sum3 at *; omega

def freqAt (L : List (Box d)) (F : Box d → Nat) (i : Fin d) (v : Z) :=
  total L (fun b => F b * touch b i v)

def absent (L : List (Box d)) (F : Box d → Nat) (i : Fin d) (v : Z) :=
  total L (fun b => F b * miss b i v)

theorem split_total (L : List (Box d)) (F : Box d → Nat) (i : Fin d) (v : Z) :
    freqAt L F i v + absent L F i v = total L F := by
  unfold freqAt absent
  rw [← total_plus]
  apply same; intro b _
  rw [← Nat.left_distrib,split_hit,Nat.mul_one]

theorem absent_sum (L : List (Box d)) (F : Box d → Nat) (i : Fin d)
    (h : ∀ b, F b ≠ 0 → wide b i = 1) :
    sum3 (absent L F i) = total L F := by
  unfold absent
  rw [sum3tot]
  apply same; intro b _
  by_cases e : F b = 0
  · simp [e,sum3]
  · unfold sum3
    rw [← Nat.left_distrib,← Nat.left_distrib]
    change F b * sum3 (miss b i) = F b
    rw [miss_sum b i (h b e), Nat.mul_one]

theorem mass_at (L : List (Box d)) (F : Box d → Nat) (i : Fin d)
    (r : Nat) (h : ∀ b, F b ≠ 0 → wide b i = r) :
    sum3 (freqAt L F i) = (1+r) * total L F := by
  unfold freqAt
  rw [sum3tot,← total_scale]
  apply same; intro b _
  by_cases e : F b = 0
  · simp [e,sum3]
  · unfold sum3
    rw [← Nat.left_distrib,← Nat.left_distrib]
    have p : sum3 (touch b i) = 1+r := (side_mass (axis b i)).trans (by rw [←h b e])
    rw [show touch b i 0 + touch b i 1 + touch b i 2 = 1+r from p,Nat.mul_comm]

def face (L : List (Box d)) (F : Box d → Nat) (i k : Fin d) (v w : Z) :=
  total L (fun b => F b * touch b i v * touch b k w)

theorem face_flip (L : List (Box d)) (F : Box d → Nat) (i k : Fin d) (v w : Z) :
    face L F i k v w = face L F k i w v := by
  apply same; intro b _; rw [Nat.mul_right_comm]

theorem face_add (L : List (Box d)) (F G : Box d → Nat) (i k : Fin d) (v w : Z) :
    face L (fun b => F b + G b) i k v w = face L F i k v w + face L G i k v w := by
  simp only [face,Nat.add_mul,total_plus]

theorem face_sum (L : List (Box d)) (F : Box d → Nat) (i k : Fin d) (v : Z)
    (r : Nat) (h : ∀ b, F b ≠ 0 → wide b k = r) :
    sum3 (face L F i k v) = (1+r) * freqAt L F i v :=
  mass_at L (fun b => F b * touch b i v) k r
    (fun b e => h b (by intro t; simp [t] at e))

end Ternary.Sora
