import Ternary.PuffbirdExclusion

/-! A doubled direction excludes every other minimum. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem no_secondary (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (p : ∀ i, Ready L i → i=s ∨ i=t ∨ i=j)
    (n : Ready L t) : False := by
  have jj : ¬Ready L j := fun q => Goldfinch.no_four h m d n q
  obtain ⟨v,n⟩ := n
  obtain ⟨u,l⟩ := any_other α
  obtain ⟨a,b,c,x⟩ := d u l
  have e := J_order x.sep
  have ⟨_,_,sa,sb,sc,_,ta,tb,tc,ja,jb,jc,_⟩ := e
  have off (i : I) (a₀ : s≠i) (b₀ : t≠i) (c₀ : j≠i) : ¬Ready L i := by
    intro z
    rcases p i z with i|i|i
    · exact a₀ i.symm
    · exact b₀ i.symm
    exact c₀ i.symm
  exact impossible h m d ((d u l).across h n) e jj
    (off c sa ta ja) (off a sb tb jb) (off b sc tc jc)

/-- At size 78 a direction carrying two minimum planes
cannot coexist with even one minimum on another direction. -/
theorem isolated (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    ∀ i, Ready L i → i=s := by
  rcases Chough.reduced h m p with ⟨t,j,_,_,_,n,g⟩|q
  · obtain ⟨α,l⟩ := has_skip (s:=s) (L:=L) (Nat.le_antisymm (Grouse.two h m s) p)
    have d : Band L s t j α := fun u i => g u (l u i)
    intro i r
    rcases n i r with k|k|k
    · exact k
    · exact False.elim (no_secondary h m d n (k ▸ r))
    have b : Band L s j t α := fun u i => (d u i).swap
    exact False.elim (no_secondary h m b (fun o z => (n o z).imp id Or.symm) (k ▸ r))
  exact q

theorem doubled_cost (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    sumI (many L)≤2 ∧ 754≤Skylark.W L ∧ 286≤total L pairs := by
  have x := Goldfinch.single_axis h m (isolated h m p)
  have r := sumI_mono (count_cost h)
  have g : sumI (fun _ : I => 126) = 756 := by rfl
  rw [g,sumI_add,total_depth] at r
  unfold Skylark.W
  rw [total_plus,total_const] at r ⊢
  omega

end Ternary.Puffbird
