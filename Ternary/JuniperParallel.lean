import Ternary.KingbirdCentre

/-! Saturating the three parallel columns at a blank endpoint. -/
namespace Ternary.Juniper
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A child with its three lines parallel to p pays a tax for every edge at p. -/
theorem child_room {B : List (Box 5)} {p : Fin 5} (h : Double B) (y : C B 0=0)
    (v : C B 1=3) (d : Xi B p=3) :
    Zinc.deg B p+24≤3*C B 2 := by
  obtain ⟨s,f,c⟩ := Birch.charge h y v
  have z : p=s := by
    apply Classical.byContradiction; intro n
    have := c.off p n; omega
  subst s
  exact c.hub

theorem cut_low (r : Profile L) (z : nPair L i 1=0) (e : nPair L i 2=3) :
    ∀ v, C (restrictList L i v) 0=0 ∧ C (restrictList L i v) 1=3 := by
  have y : faceSum L i 0=nGap L i 0+2*nPair L i 1 := Chough.transfer L i 0
  have t : faceSum L i 1=nGap L i 1+2*nPair L i 2 := Chough.transfer L i 1
  have := halves L i 0; have := halves L i 1; have := r.point; have := r.lines
  have := Hazel.base_price (restrict_double r.cov i 0)
  have := Hazel.base_price (restrict_double r.cov i 1)
  have := Hazel.base_price (restrict_double r.cov i 2)
  unfold faceSum at y t
  intro v
  have V : v=0 ∨ v=1 ∨ v=2 :=
    (show ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 by decide) v
  rcases V with a|a|a <;> rw [a] <;> omega

theorem cut_line (r : Profile L) (ij : i≠j)
    (z : nPair L i 1=0) (w : nPair L j 1=3)
    (e : nPair L i 2=3) (f : Xij L i j=3)
    {p : Fin 5} (k : Keeps i j p) (v : Letter) :
    Xi (restrictList L i v) p=3 := by
  have y := Y_sum L i j ij
  rw [← Thornbill.line_eq,w,f] at y
  simp only [sum3,one_eq L _ ij k] at y
  have b (u : Letter) : Xi (restrictList L i u) p≤3 := by
    rw [← (cut_low r z e u).2,← sum_Xi]
    exact sumI_ge _ p
  have := b 0; have := b 1; have := b 2
  have V : v=0 ∨ v=1 ∨ v=2 :=
    (show ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 by decide) v
  rcases V with a|a|a <;> rw [a] <;> omega

end Ternary.Juniper
