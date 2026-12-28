import Ternary.BellbirdPlanes

/-! A lower bound on common rank-two projections. -/
namespace Ternary.Bellbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- The bridge payment retains three singleton losses and the
cost of an orphan rank-two projection at the remaining letter. -/
theorem charging (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (d : Twin L s α) :
    10+7*C L 0+2*nGap L s 1+8*nGap L s 3+8*total L (stray s α) ≤
      8*total L (bridge s α) := by
  obtain ⟨r,_,w,_⟩ := wide h m p d
  have y : 248≤width L s+C L 6 := by omega
  have k : 6≤cutFee L s α (atRank s pointLine) := local_low h s α
  have := third_size h m d
  have := low_bill h
  obtain ⟨b,e⟩ := selected_costs h d
  have := mass h s α
  have := price L s α
  omega

/-- Count actual shared occurrences; neither the centre nor either
J pair was fixed in advance. -/
theorem two_bridges (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (d : Twin L s α) :
    2+nGap L s 3+total L (stray s α)≤total L (bridge s α) := by
  have := charging h m p d
  omega

theorem bridge_data {x : Box 6} (q : 0<bridge s α x) :
    pairs x=3 ∧ bit x s=1 ∧ ht x s α=0 ∧
      (∀ u, u≠α → ht x s u=1) := by
  unfold bridge at q
  split at q
  next z =>
    have := hit_cases x s α
    have := Kestrel.bits x s
    unfold Puffbird.rest outsideRank at z
    refine ⟨by omega,by omega,by omega,?_⟩
    intro u l
    obtain ⟨v,r,g⟩ := third_letter α u
    have y := two_letters s l r.symm g x
    have := hit_cases x s u; have := hit_cases x s v
    unfold Puffbird.rest at y
    omega
  omega

end Ternary.Bellbird
