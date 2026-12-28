import Ternary.FirecrestTriple

/-! At most two minimum planes in a six-dimensional size-78 cover. -/
namespace Ternary.Firecrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- The count is over all eighteen letter planes, not just the axes. -/
theorem two_marks (h : Double L) (m : L.length=78) : sumI (many L)≤2 := by
  classical
  by_cases p : ∃ s, Ready L s
  · obtain ⟨s,n⟩ := p
    obtain ⟨t,j,g,st,sj,tj⟩ := contains_three h n
    apply Goldfinch.budget _ g
    have := no_double_mark h m s
    have := no_double_mark h m t
    have := no_double_mark h m j
    by_cases y : 0<many L t
    · have z : ¬0<many L j := fun q =>
        no_triple h m st sj tj n ((count_axis L t).2.2 y) ((count_axis L j).2.2 q)
      omega
    omega
  have z (s : I) : many L s=0 := by
    have y : ¬0<many L s := fun a => p ⟨s,(count_axis L s).2.2 a⟩
    omega
  simp [sumI,z]

theorem floor754 (h : Double L) (m : L.length=78) :
    754≤Skylark.W L ∧ 286≤total L pairs := by
  have r := sumI_mono (count_cost h)
  have g : sumI (fun _ : I => 126) = 756 := by rfl
  rw [g,sumI_add,total_depth] at r
  have := two_marks h m
  unfold Skylark.W
  rw [total_plus,total_const] at r ⊢
  omega

theorem remaining_marks (h : Double L) (m : L.length=78) :
    (sumI (many L)=1 ∧ Skylark.W L=755) ∨
    (sumI (many L)=2 ∧ (Skylark.W L=754 ∨ Skylark.W L=755)) := by
  have r := sumI_mono (count_cost h)
  have g : sumI (fun _ : I => 126) = 756 := by rfl
  rw [g,sumI_add,total_depth] at r
  have y := Curlew.six L h
  change Skylark.W L + 25 ≤ 10*L.length at y
  have := two_marks h m
  have := (floor754 h m).1
  unfold Skylark.W at *
  omega

end Ternary.Firecrest
