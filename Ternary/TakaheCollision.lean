import Ternary.TakaheSections

/-! Each ordinary cube would force four demands on three surviving directions. -/
namespace Ternary.Takahe
open Lower Chart
set_option maxHeartbeats 2540000
set_option maxRecDepth 4096

open Joint hiding row D
open DawnMix Hillstar Woodhen
variable {A U : List (Box 4)}

theorem not_shared (h : Mixed A U) {i : Fin 4} (z : Critical A U i) {b : Box 4} (m : b∈A)
    (v : Fin 3) (k : Fin 3) (p : pairs (shrink b i)=2)
    (x : isPair (axis (shrink b i) k)=1) :
    (axis b i).hit v * D (restrictList U i v) 1 k=0 := by
  by_cases q : (axis b i).hit v=0
  · simp [q]
  have eq : (axis b i).hit v=1 := by have := side_le (axis b i) v; omega
  have r := degree_pos _ 2 k _ (Aracari.project_mem m eq) p x
  obtain ⟨a,l,c⟩ := section0 h z.1 i v
  obtain ⟨e,w⟩ := section1 h z v
  have y := detached (letter h i v) a l e c w k
  have t : D (restrictList U i v) 1 k=0 := by omega
  rw [t,Nat.mul_zero]

theorem local_cap (h : Mixed A U) {i : Fin 4} (z : Critical A U i) {b : Box 4} (m : b∈A)
    (p : pairs (shrink b i)=2) (k : Fin 3) :
    isPair (axis (shrink b i) k) +
      sum3 (fun v => (axis b i).hit v * D (restrictList U i v) 1 k) ≤ 1 := by
  have c := one_copy U i k
  have r := z.2.2
  have y := axis_line h z.1 (Violet.away i k)
  have cost (v) : (axis b i).hit v * D (restrictList U i v) 1 k
      ≤ D (restrictList U i v) 1 k := by
    simpa using Nat.mul_le_mul_right (D (restrictList U i v) 1 k) (side_le (axis b i) v)
  by_cases x : isPair (axis (shrink b i) k)=1
  · have z0 (v) := not_shared h z m v k p x
    simp only [sum3,z0,x,Nat.add_zero,Nat.le_refl]
  · have g : isPair (axis (shrink b i) k)=0 := by
      cases e : axis (shrink b i) k <;> simp [e,isPair] at x ⊢
    have := cost 0
    have := cost 1
    have := cost 2
    simp only [sum3] at c ⊢
    omega

theorem exclude (h : Mixed A U) (i : Fin 4) : ¬Critical A U i := by
  intro z
  have u : 0<D A 3 i := by rw [z.2.1]; decide
  obtain ⟨b,m,x,y⟩ := degree_witness A 3 i u
  have p : pairs (shrink b i)=2 := by have := pairs_shrink b i; omega
  have l := sumI_mono (local_cap h z m p)
  have c (v) := (section1 h z v).2
  have f := side_total (axis b i)
  simp only [sum3,sumI_add,sumI_mul,sumI_pairs,degree_sum,c,p,Nat.mul_one,
    Myrtle.sumOne] at l
  omega

end Ternary.Takahe
