import Ternary.FlagTest

/-! Pull the flag inequality back along three commuting flips.
Indices may repeat: this is essential to obtain complete squares
when summing over the two auxiliary indices. -/
namespace Ternary.Chart.Cube.Flag
open Lower
variable {d : Nat} (L : List (Box d)) (b : Box d) (i j k : Fin d)

def evaluate (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (c : Window d) :=
  f (good L c i) (good L c j) (good L c k)
    (good L (flip b c i) j) (good L (flip b c i) k)
    (good L (flip b c j) i) (good L (flip b c j) k)
    (good L (flip b c k) i) (good L (flip b c k) j)

/- Lift any symmetric eight-vertex inequality into the flip orbit.
No distinctness hypothesis on the three directions is needed. -/
set_option maxHeartbeats 1200000 in
theorem orbit_check
    (outlay income : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (test : ∀ i0 i2 i4 i6 j0 j1 j4 j5 k0 k1 k2 k3 : Fin 2,
        outlay i0 j0 k0 j1 k1 i2 k2 i4 j4 +
        outlay i0 j1 k1 j0 k0 i2 k3 i4 j5 +
        outlay i2 j0 k2 j1 k3 i0 k0 i6 j4 +
        outlay i2 j1 k3 j0 k2 i0 k1 i6 j5 +
        outlay i4 j4 k0 j5 k1 i6 k2 i0 j0 +
        outlay i4 j5 k1 j4 k0 i6 k3 i0 j1 +
        outlay i6 j4 k2 j5 k3 i4 k0 i2 j0 +
        outlay i6 j5 k3 j4 k2 i4 k1 i2 j1 ≤
        income i0 j0 k0 j1 k1 i2 k2 i4 j4 +
        income i0 j1 k1 j0 k0 i2 k3 i4 j5 +
        income i2 j0 k2 j1 k3 i0 k0 i6 j4 +
        income i2 j1 k3 j0 k2 i0 k1 i6 j5 +
        income i4 j4 k0 j5 k1 i6 k2 i0 j0 +
        income i4 j5 k1 j4 k0 i6 k3 i0 j1 +
        income i6 j4 k2 j5 k3 i4 k0 i2 j0 +
        income i6 j5 k3 j4 k2 i4 k1 i2 j1)
    (c : Window d) :
    orbit b i j k (evaluate L b i j k outlay) c ≤ orbit b i j k (evaluate L b i j k income) c := by
  have e1i : flip b (flip b c i) i = c := by rw [flip_back]
  have e2i : flip b (flip b c j) i = (flip b (flip b c i) j) := by rw [flip_comm b c j i]
  have e2j : flip b (flip b c j) j = c := by rw [flip_back]
  have e3i : flip b (flip b (flip b c i) j) i = (flip b c j) := by rw [flip_comm b (flip b c i) j i, flip_back]
  have e3j : flip b (flip b (flip b c i) j) j = (flip b c i) := by rw [flip_back]
  have e4i : flip b (flip b c k) i = (flip b (flip b c i) k) := by rw [flip_comm b c k i]
  have e4j : flip b (flip b c k) j = (flip b (flip b c j) k) := by rw [flip_comm b c k j]
  have e4k : flip b (flip b c k) k = c := by rw [flip_back]
  have e5i : flip b (flip b (flip b c i) k) i = (flip b c k) := by rw [flip_comm b (flip b c i) k i, flip_back]
  have e5j : flip b (flip b (flip b c i) k) j = (flip b (flip b (flip b c i) j) k) := by rw [flip_comm b (flip b c i) k j]
  have e5k : flip b (flip b (flip b c i) k) k = (flip b c i) := by rw [flip_back]
  have e6i : flip b (flip b (flip b c j) k) i = (flip b (flip b (flip b c i) j) k) := by rw [flip_comm b (flip b c j) k i, flip_comm b c j i]
  have e6j : flip b (flip b (flip b c j) k) j = (flip b c k) := by rw [flip_comm b (flip b c j) k j, flip_back]
  have e6k : flip b (flip b (flip b c j) k) k = (flip b c j) := by rw [flip_back]
  have e7i : flip b (flip b (flip b (flip b c i) j) k) i = (flip b (flip b c j) k) := by rw [flip_comm b (flip b (flip b c i) j) k i, flip_comm b (flip b c i) j i, flip_back]
  have e7j : flip b (flip b (flip b (flip b c i) j) k) j = (flip b (flip b c i) k) := by rw [flip_comm b (flip b (flip b c i) j) k j, flip_back]
  have e7k : flip b (flip b (flip b (flip b c i) j) k) k = (flip b (flip b c i) j) := by rw [flip_back]
  have g1i : good L (flip b c i) i = good L c i := by
    rw [good_flip]
  have g2j : good L (flip b c j) j = good L c j := by
    rw [good_flip]
  have g3i : good L (flip b (flip b c i) j) i = good L (flip b c j) i := by
    rw [← e2i, good_flip]
  have g3j : good L (flip b (flip b c i) j) j = good L (flip b c i) j := by
    rw [good_flip]
  have g4k : good L (flip b c k) k = good L c k := by
    rw [good_flip]
  have g5i : good L (flip b (flip b c i) k) i = good L (flip b c k) i := by
    rw [← e4i, good_flip]
  have g5k : good L (flip b (flip b c i) k) k = good L (flip b c i) k := by
    rw [good_flip]
  have g6j : good L (flip b (flip b c j) k) j = good L (flip b c k) j := by
    rw [← e4j, good_flip]
  have g6k : good L (flip b (flip b c j) k) k = good L (flip b c j) k := by
    rw [good_flip]
  have g7i : good L (flip b (flip b (flip b c i) j) k) i = good L (flip b (flip b c j) k) i := by
    rw [← e6i, good_flip]
  have g7j : good L (flip b (flip b (flip b c i) j) k) j = good L (flip b (flip b c i) k) j := by
    rw [← e5j, good_flip]
  have g7k : good L (flip b (flip b (flip b c i) j) k) k = good L (flip b (flip b c i) j) k := by
    rw [good_flip]
  let g (u : Window d) (a : Fin d) : Fin 2 := ⟨good L u a, good_bit L u a⟩
  simp only [orbit, evaluate, e1i, e2i, e2j, e3i, e3j, e4i, e4j, e4k, e5i, e5j, e5k, e6i, e6j, e6k, e7i, e7j, e7k, g1i, g2j, g3i, g3j, g4k, g5i, g5k, g6j, g6k, g7i, g7j, g7k]
  exact test
    (g c i) (g (flip b c j) i) (g (flip b c k) i) (g (flip b (flip b c j) k) i)
    (g c j) (g (flip b c i) j) (g (flip b c k) j) (g (flip b (flip b c i) k) j)
    (g c k) (g (flip b c i) k) (g (flip b c j) k) (g (flip b (flip b c i) j) k)

theorem local_cube (c : Window d) :
    orbit b i j k (evaluate L b i j k outlay) c ≤ orbit b i j k (evaluate L b i j k income) c :=
  orbit_check L b i j k outlay income vertices c

theorem cube_walk (P Q : Nat) :
    walk P Q b (evaluate L b i j k outlay) ≤ walk P Q b (evaluate L b i j k income) := by
  have h := walk_mono P Q b (fun c _ => local_cube L b i j k c)
  rw [average, average] at h
  omega

end Ternary.Chart.Cube.Flag
