import Ternary.CaciqueEscape

/-! Two distinct rank-four occurrences miss the transverse letter. -/
namespace Ternary.Cacique
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A rank-four occurrence whose only front pair misses the transverse mark,
with its first letter selected. -/
def escape (s t j : I) (α v : Letter) : Weight :=
  fun x => if bit x s=0 ∧ ht x s α=0 ∧ bit x t=1 ∧ ht x t v=0 ∧
    bit x j=0 ∧ back s t j x=3 then 1 else 0

theorem pay (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) :
    1≤total L (tone a b l r (escape s t j α v)) := by
  obtain ⟨u,w,x,i,g,n,tx⟩ := tip_escape h m d f e p
  have y : ht x s α=0 := by rw [single_flag n.bs n.sx]; simp [Towhee.flag,i]
  have z := Sora.term g (tone a b l r (escape s t j α v))
  have k : tone a b l r (escape s t j α v) x=1 := by
    simp [tone,shade,n.ax,n.bx,escape,n.bs,n.bt,n.bj,tx,y,n.high]
  rwa [k] at z

theorem two_escapes (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) :
    2≤total L (escape s t j α v) := by
  obtain ⟨l,r,p⟩ := first_repeat h m d f e
  obtain ⟨w,z,n,q⟩ := second_repeat h m d f e l r
  have y := pay h m d f e p
  have y' := pay h m d f e q
  let F := escape s t j α v
  have cost : total L (tone a b l r F) + total L (tone a b w z F) ≤ total L F := by
    rw [← total_plus]
    apply total_le
    intro x _
    by_cases i : tone a b l r F x=0
    · by_cases g : tone a b w z F x=0
      · simp [i,g]
      simp [i,(tint g).2.2.2]
    obtain ⟨i₀,i₁,_,i₂⟩ := tint i
    have g : tone a b w z F x=0 := by
      apply Classical.byContradiction; intro k
      obtain ⟨k₀,k₁,_⟩ := tint k
      exact n.elim (fun a => a (i₀.symm.trans k₀)) (fun b => b (i₁.symm.trans k₁))
    simp [g,i₂]
  unfold F at cost
  omega

end Ternary.Cacique
