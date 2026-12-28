import Ternary.PuffbirdRest

/-! The support and no-shared-hole rules give the admissible rows. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem allowed (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (y : Letter) {x : Box 6} (p : x∈L) :
    admit (bit x s) (ht x s α) (bit x t) (ht x t v) (bit x j) (ht x j y) (back s t j x) := by
  have first (i : 0<rest s α x) :
      (back s t j x=0 → bit x t=1 ∧ bit x j=1) ∧
      (back s t j x=1 ∨ back s t j x=2 → bit x t=0 ∧ bit x j=0 ∧ ht x t v=0) := by
    obtain ⟨u,k,a₀⟩ := selected x i
    obtain ⟨g,n⟩ := J_shape (d u k) p a₀
    refine ⟨g,fun j₀ => ⟨(n j₀).1,(n j₀).2,?_⟩⟩
    rcases hit_cases x t v with q|q
    · exact q
    obtain ⟨w,b₀⟩ := touches x j
    have q₀ : live s t j x≠0 := by
      rcases j₀ with z|z <;> simp [live,rk,Kestrel.mark,z]
    exact False.elim (no_shared h m d f k e (pin_live h (d u k) p q₀ a₀ q b₀))
  have := hit_cases x s α; have := hit_cases x t v; have := hit_cases x j y
  refine ⟨bits _ _,by omega,bits _ _,by omega,bits _ _,by omega,back_cap e x,first,?_⟩
  intro i
  have z := J_shape f p i
  rw [← back_rot s t j] at z
  refine ⟨fun g => ⟨(z.1 g).2,(z.1 g).1⟩,fun r => ⟨(z.2 r).2,(z.2 r).1,?_⟩⟩
  by_cases g : 0<rest s α x
  · have := (first g).2 r; omega
  unfold rest at g
  omega

end Ternary.Puffbird
