import Ternary.CockatooRim

/-! A fixed colour occupies a cell at most once across both types of rims. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- The high entries with a transverse pair, in either direction. -/
def Wing (s t j : I) (u : Letter) (x : Box 6) : Prop :=
  ht x s u=1 ∧ back s t j x=3 ∧ (bit x j=1 ∨ bit x t=1)

instance wingDec (x : Box 6) : Decidable (Wing s t j u x) := by
  unfold Wing; infer_instance

def wing (s t j : I) (u : Letter) : Weight :=
  fun x => if Wing s t j u x then 1 else 0

theorem wing_uniform (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x : Box 6} (p : x∈L)
    (m : tone a b l r (wing s t j u) x≠0) :
    Uniform L s t j a b c x (tone a b l r (wing s t j u)) := by
  obtain ⟨la,rb,q,_⟩ := tint m
  have g : Wing s t j u x := by simpa [wing] using q
  obtain ⟨sx,bx,jx⟩ := g
  refine ⟨bx,?_⟩
  intro y py n
  obtain ⟨la',rb',q',ft⟩ := tint n
  have g' : Wing s t j u y := by simpa [wing] using q'
  refine ⟨by rw [ft]; simp [wing,g'],g'.2.1,la.trans la'.symm,rb.trans rb'.symm,?_⟩
  obtain ⟨o,po,so,no,co⟩ := diagonal_letter h d (rearSix e) (notch x c)
  have k := once_any h d e p sx bx jx po so no
  have k' := once_any h d e py g'.1 g'.2.1 g'.2.2 po so no
  rw [la,rb] at k
  rw [la',rb'] at k'
  apply Classical.byContradiction
  intro ne
  have := (split_hits o c ne).1
  have := (mark_axis (rearSix e) o).1 no
  omega

theorem single_cell (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (l r v w : Letter) :
    cell L s t j u v w (tone a b l r (wing s t j u)) ≤ 1 := by
  by_cases z : 0<cell L s t j u v w (tone a b l r (wing s t j u))
  · obtain ⟨x,p,k⟩ := obtain_point z
    have n : tone a b l r (wing s t j u) x≠0 := by
      intro i; simp [i] at k
    exact mask_cap h d e (wing_uniform h d e p n) v w
  omega

end Ternary.Cockatoo
