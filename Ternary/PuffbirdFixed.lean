import Ternary.PuffbirdDepth

/-! Fixed totals of both kinds of plane and expansion by rear rank. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem both_bills (d : Band L s t j α) (f : Slot L true t j s v) :
    onTwo L s α (fixedS s t j)=2*84636 ∧
      cutFee L t v (fixedT s t j)=38988 := by
  obtain ⟨p,q,i,k,n⟩ := Sora.other α
  have amt (u : Letter) (m : u≠α) :
      cutFee L s u (fixedS s t j)=84636 := by
    obtain ⟨a,b,c,g⟩ := d u m
    simp only [cutFee,fixedS,J_back g]
    exact g.cost (fun a b c _ _ => billS (a+b+c))
  refine ⟨?_,?_⟩
  · unfold onTwo
    rw [rest_total L s i k n,amt p i,amt q k]
  obtain ⟨a,b,c,g⟩ := f
  simp only [cutFee,fixedT,back_rot s t j,J_back g]
  exact g.cost (fun a b c j s => billT s j (a+b+c))

def unit (s t j : I) (F : Nat → Nat) : Weight :=
  fun x => F (back s t j x)

/-- Re-express an arbitrary charge on the rear rank at a cell. -/
theorem cell_total (L : List (Box 6)) (e : Six s t j a b c) (u v w : Letter)
    (F : Nat → Nat) :
    cell L s t j u v w (unit s t j F) =
    F 0*Kestrel.count L s t j 0 u v w + F 1*Kestrel.count L s t j 1 u v w +
    F 2*Kestrel.count L s t j 2 u v w + F 3*Kestrel.count L s t j 3 u v w := by
  unfold Kestrel.count
  simp only [← cell_scale,← cell_add]
  apply Kestrel.cell_eq
  intro x _ _ _ _
  have := back_cap e x
  rcases (show back s t j x=0 ∨ back s t j x=1 ∨ back s t j x=2 ∨
      back s t j x=3 by omega) with i|i|i|i <;>
    simp [i,unit,rk,Kestrel.mark]

end Ternary.Puffbird
