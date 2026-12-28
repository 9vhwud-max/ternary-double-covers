import Ternary.WoodhenReverse

/-! A line triangle lights all three reverse letters. -/
namespace Ternary.Woodhen
open Lower Chart
set_option maxHeartbeats 2510000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {d : Nat} {A U : List (Box (d+1))}

def Rigid (L : List (Box d)) :=
  C L 1=0 ∨ (C L 0=0 ∧ C L 1=3)

theorem pin (h : Mixed A U) (p : Rigid A) (i : Fin (d+1)) :
    D A 1 i=0 ∨ (C A 0=0 ∧ D A 1 i=3) := by
  by_cases x : D A 1 i=0
  · exact Or.inl x
  rcases p with e|⟨u,v⟩
  · have := degree_le A 1 i
    omega
  exact Or.inr ⟨u,triple h u v i (by omega)⟩

theorem lit (h : Mixed A U) (i : Fin (d+1))
    (p : C A 0=0) (q : D A 1 i=3) (x : Fin 3) :
    C (restrictList A i x) 0=2 := by
  have s := fixed_points A i
  have z (v) : C (restrictList A i v) 0 ≤ 2 := by
    have := congruence (letter h i v)
    have := point_cap A i v
    omega
  have := z 0
  have := z 1
  have := z 2
  simp only [sum3] at s
  have r : x=0 ∨ x=1 ∨ x=2 := by revert x; decide
  rcases r with rfl|rfl|rfl <;> omega

theorem forward {i j : Fin (d+1)} {k : Fin d} (e : Violet.away i k=j)
    (b : Box (d+1)) (m : b∈A) (p : pairs b=2)
    (u : isPair (axis b i)=1) (v : isPair (axis b j)=1) :
    ∃ x, 0<D (restrictList A i x) 1 k := by
  have z := side_total (axis b i)
  have := side_le (axis b i) 0
  have := side_le (axis b i) 1
  have := side_le (axis b i) 2
  have t : ∃ x, (axis b i).hit x=1 := by
    by_cases f : (axis b i).hit 0=1
    · exact ⟨0,f⟩
    · exact ⟨1,by omega⟩
  obtain ⟨x,a⟩ := t
  refine ⟨x,degree_pos _ 1 k (shrink b i) ?_ ?_ ?_⟩
  · apply List.mem_map.mpr
    exact ⟨b,List.mem_filter.mpr ⟨m,decide_eq_true a⟩,rfl⟩
  · have := pairs_shrink b i
    omega
  · rw [Violet.away_axis,e,v]

end Ternary.Woodhen
