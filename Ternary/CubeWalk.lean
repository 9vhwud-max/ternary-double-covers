import Ternary.CubeTest
import Ternary.Orbit

/-! Average the twelve-edge inequality over translates. We sample axes
with replacement; flips commute even when two or three axes coincide. -/
namespace Ternary.Chart.Cube
open Lower
variable {d : Nat} (L : List (Box d)) (b : Box d) (i j k : Fin d)

def debit (c : Window d) := loss (good L c i) (good L c j) (good L c k)

def credit (c : Window d) :=
  gain (good L c i) (good L c j) (good L c k)
    (rectangle L b c i j) (rectangle L b c i k) (rectangle L b c j k)

def orbit (f : Window d → Nat) (c : Window d) :=
    f c +
    f (flip b c i) +
    f (flip b c j) +
    f (flip b (flip b c i) j) +
    f (flip b c k) +
    f (flip b (flip b c i) k) +
    f (flip b (flip b c j) k) +
    f (flip b (flip b (flip b c i) j) k)

set_option maxHeartbeats 1200000 in
theorem local_cube (c : Window d) :
    orbit b i j k (debit L i j k) c ≤ orbit b i j k (credit L b i j k) c := by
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
  simp only [orbit, debit, credit, rectangle, e1i, e2i, e2j, e3i, e3j, e4i, e4j, e4k, e5i, e5j, e5k, e6i, e6j, e6k, e7i, e7j, e7k, g1i, g2j, g3i, g3j, g4k, g5i, g5k, g6j, g6k, g7i, g7j, g7k]
  exact vertices
    (g c i) (g (flip b c j) i) (g (flip b c k) i) (g (flip b (flip b c j) k) i)
    (g c j) (g (flip b c i) j) (g (flip b c k) j) (g (flip b (flip b c i) k) j)
    (g c k) (g (flip b c i) k) (g (flip b c j) k) (g (flip b (flip b c i) j) k)

theorem average (P Q : Nat) (f : Window d → Nat) :
    walk P Q b (orbit b i j k f) = 8 * walk P Q b f := by
  have e (g : Window d → Nat) (u v : Fin d) :
      walk P Q b (fun c => g (flip b (flip b c u) v)) = walk P Q b g :=
    (walk_flip P Q b u (fun c => g (flip b c v))).trans (walk_flip P Q b v g)
  have t : walk P Q b (fun c => f (flip b (flip b (flip b c i) j) k)) = walk P Q b f :=
    (walk_flip P Q b i (fun c => f (flip b (flip b c j) k))).trans (e f j k)
  unfold orbit
  simp only [walk_add, t, e, walk_flip]; omega

theorem cube_walk (P Q : Nat) :
    walk P Q b (debit L i j k) ≤ walk P Q b (credit L b i j k) := by
  have h := walk_mono P Q b (fun c _ => local_cube L b i j k c)
  rw [average, average] at h
  omega

end Ternary.Chart.Cube
