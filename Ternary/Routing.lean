import Ternary.Moments
import Ternary.FullSquare

/-!
# Route full squares to blocked directions

For each ordered pair of distinct axes, swap the two unit boxes at
the base corner, then flip twice along the partner. Both operations
preserve the total incidence weight. For coincident axes it suffices
to pay one unit for each good direction.
-/
namespace Ternary.Chart
open Lower
variable {d : Nat} {L : List (Box d)}

private theorem mul_end {n : Nat} (f : Fin n → Nat) (b : Nat) :
    sumI (fun i => f i*b) = b*sumI f := by simp only [Nat.mul_comm _ b,sumI_mul]

private def routePrice (L : List (Box d)) (i j : Fin d) (b : Box d) (c : Window d) :=
  good L c i * (if j=i then 1 else 0) + isPair (axis b i) * ex L c i * isPair (axis b j)

private theorem routePrice_sum (L : List (Box d)) (b : Box d) (c : Window d) :
    sumI (fun i => sumI (fun j => routePrice L i j b c)) = goodN L c + pairs b*excluded L c b := by
  unfold routePrice
  simp only [sumI_add, sumI_mul, sumI_pairs, sumI_delta, Nat.mul_one, mul_end]
  rfl

private theorem route_pair (P Q : Nat) (h : Double L) (i j : Fin d) :
    total L (fun b => walk P Q b (fun c => rectangle L b c i j)) ≤
      total L (fun b => walk P Q b (routePrice L i j b)) := by
  by_cases he : i = j
  · subst j
    apply total_le
    intro b _
    apply walk_mono
    intro c _
    have hg := good_bit L c i
    have ht : good L c i = 0 ∨ good L c i = 1 := by omega
    rcases ht with ht|ht <;> simp [rectangle, routePrice, good_flip, ht]
  · have hp (b : Box d) :
        walk P Q b (routePrice L i j b) =
          walk P Q b (fun c => isPair (axis b i) * ex L (flip b (flip b c i) j) i * isPair (axis b j)) := by
      have hv (c : Window d) : routePrice L i j b c = isPair (axis b i)*ex L c i*isPair (axis b j) := by
        simp [routePrice, Ne.symm he]
      have ew := walk_flip P Q b i (fun c => routePrice L i j b (flip b c j))
      rw [walk_flip] at ew
      simpa only [hv] using ew.symm
    simp only [hp, walk_total]
    exact census_mono P Q (fun c => rectangle_bound h c i j he)

/-- The second routed direction must be a pair of the destination box.
Keeping this factor rather than the ambient dimension improves the moment. -/
theorem route_tight (P Q : Nat) (h : Double L) :
    total L (fun b => walk P Q b (Cube.allSquares b L)) ≤
      census P Q (fun c => total (units L c) (fun b => goodN L c + pairs b*excluded L c b)) := by
  have he := sumI_mono (fun i => sumI_mono (fun j => route_pair P Q h i j))
  simp only [sumI_swap, ← walk_axes, routePrice_sum] at he
  apply Nat.le_trans he
  rw [walk_total]
  exact Nat.le_refl _

theorem route (P Q : Nat) (h : Double L) :
    total L (fun b => walk P Q b (Cube.allSquares b L)) ≤
      census P Q (fun c => total (units L c) (fun b => goodN L c + (d+1)*excluded L c b)) := by
  apply Nat.le_trans (route_tight P Q h)
  apply census_mono
  intro c
  apply total_le
  intro b _
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le.step (pairs_le b))) _

end Ternary.Chart
