import Ternary.GuillemotTransverse

/-! Three common words give a cap of eighteen, including unselected cells. -/
namespace Ternary.Guillemot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def Common (L : List (Box 6)) (s t j a b c : I) (l r z : Letter) :=
  ∀ x∈L, core s t j x=1 → ht x a l=1 → ht x b r=1 ∧ ht x c z=1

theorem core_data {x : Box 6} (p : core s t j x=1) :
    bit x s=1 ∧ bit x t=1 ∧ bit x j=1 ∧ back s t j x=0 := by
  have e : front s t j x=3 ∧ back s t j x=0 := by
    unfold core heavy rk Kestrel.mark at p
    split at p <;> split at p <;> omega
  obtain ⟨a,b,c⟩ := flag3 s t j x e.1
  exact ⟨a,b,c,e.2⟩

theorem shared_core (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (l : Letter) : ∃ r z, Common L s t j a b c l r z := by
  obtain ⟨r,z,k⟩ := shared h d f e l
  refine ⟨r,z,?_⟩
  intro x p q i
  obtain ⟨n,_,_,m⟩ := core_data q
  obtain ⟨u,b,g⟩ := band_hits x n α
  exact k u b x p g m i

theorem common_cap (h : Double L) (e : Six s t j a b c)
    (k : Common L s t j a b c l r z) (u v w : Letter) :
    cell L s t j u v w (stripe s t j a l) ≤ 2 := by
  refine Nat.le_trans ?_ (Nat.le_of_eq (point_exact h e u v w l r z))
  apply cell_le
  intro x p _ _ _
  unfold Kestrel.stripe
  by_cases q : core s t j x=1
  · rcases hit_cases x a l with y|y
    · simp [y]
    obtain ⟨m,n⟩ := k x p q y
    simp [m,n,q]
  have z : core s t j x=0 := by
    unfold core heavy rk Kestrel.mark at q ⊢
    by_cases m : front s t j x=3 <;> by_cases n : back s t j x=0 <;> simp [m,n] at q ⊢
  simp [z]

theorem common_z (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (l : Letter) :
    total L (stripe s t j a l)≤6 := by
  obtain ⟨r,z,k⟩ := shared_core h d f e l
  have y := cube_le (common_cap h e k)
  change cube (cells L s t j (stripe s t j a l))≤cube (fun _ _ _ => 2) at y
  rw [stripe_eight,cube_const] at y
  omega

theorem split_core (e : Six s t j a b c) (L : List (Box 6)) :
    total L (core s t j) = sum3 (fun l => total L (stripe s t j a l)) := by
  simp only [Kestrel.stripe,Sora.sum3tot,Kestrel.sum_right,hit_sum]
  apply congrArg (total L); funext x
  by_cases n : back s t j x=0
  · rw [(mark_axis e x).1 n]; simp
  simp [core,rk,Kestrel.mark,n]

theorem core_bound (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) : total L (core s t j)≤18 := by
  rw [split_core e]
  exact sum_bound (g:=fun _ => 6) (common_z h d f e)

end Ternary.Guillemot
