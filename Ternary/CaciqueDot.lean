import Ternary.CaciqueMatch

/-! A singleton using the same rear mask consumes a vacancy. -/
namespace Ternary.Cacique
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Scoring a high occurrence that is not in a prescribed sublist. -/
def dot (s t j a b c : I) (l r z : Letter) : Weight :=
  fun x => if back s t j x=3 ∧ notch x a=l ∧ notch x b=r ∧ notch x c=z then 1 else 0

theorem vacant_at (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {F : Weight} {x : Box 6}
    (p : x∈L) (sx : ht x s u=1) (tx : ht x t v=1) (jx : ht x j w=1)
    (n : Uniform L s t j a b c x F) (absent : F x=0) :
    cell L s t j u v w F=0 := by
  let G := dot s t j a b c (notch x a) (notch x b) (notch x c)
  have k : Uniform L s t j a b c x G := by
    refine ⟨n.1,?_⟩
    intro y _ q
    simp [G,dot] at q
    obtain ⟨by',ay,gy,cy⟩ := q
    exact ⟨by simp [G,dot,by',ay,gy,cy],by',ay.symm,gy.symm,cy.symm⟩
  have le (y : Box 6) (q : y∈L) : F y≤G y := by
    by_cases z : F y=0
    · simp [z]
    obtain ⟨i,bx,qa,qb,qc⟩ := n.2 y q z
    simp [G,dot,i,bx,qa,qb,qc]
  have y₀ := mask_cap h d e k v w
  have y₁ : cell L s t j u v w F≤cell L s t j u v w G :=
    cell_le (fun y q _ _ _ => le y q)
  by_cases z : cell L s t j u v w F=0
  · exact z
  have y₂ : cell L s t j u v w F=cell L s t j u v w G := by omega
  have := Sora.flawless (by
    intro y q
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le y q)))) y₂ p
  simp [sx,tx,jx,absent,G,dot,n.1] at this

end Ternary.Cacique
