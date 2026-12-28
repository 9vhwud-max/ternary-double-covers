import Ternary.StarlingOne

/-! Any fixed direction is omitted by at most four rank-five occurrences. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {o k : I}

theorem per_axis (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (ec : Six i o k a b c) (vis : ∀ l r, total L (ink a b l r)=2 →
      ∀ u, 1≤cutFee L i u (ink a b l r))
    (n : ∀ l r, Apart L i o k (hue a b i l r) (ink a b l r)) :
    nGap L i 5≤4 := by
  have y := sum_bound (fun l => sum_bound (one_fee h m d f e ec vis n l))
  simp only [Kestrel.sum_mul,Kestrel.sum_plus] at y
  rw [hue_total,painted_total] at y
  obtain ⟨q,z,_⟩ := all_paid h m d f e
  unfold Kestrel.surface at z
  omega

/-- At most four rank-five occurrences can miss any one front direction. -/
theorem four (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) :
    nGap L s 5≤4 ∧ nGap L t 5≤4 ∧ nGap L j 5≤4 := by
  have g := fun l r (p : total L (ink a b l r)=2) u => every_letter h m d f e p u
  refine ⟨per_axis h m d f e e (fun l r p u => (g l r p u).1)
    (hue_apart h m d f e s),?_,?_⟩
  · exact per_axis h m d f e (cycleSix e) (fun l r p u => (g l r p u).2.1)
      (fun l r => rotate (hue_apart h m d f e t l r))
  exact per_axis h m d f e (cycleSix (cycleSix e)) (fun l r p u => (g l r p u).2.2)
    (fun l r => rotate (rotate (hue_apart h m d f e j l r)))

theorem all_directions (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (i : I) :
    nGap L i 5≤4 := by
  obtain ⟨u,w,z⟩ := four h m d f e
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := e
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact u
  · exact w
  · exact z
  · rw [Chickadee.no_gap (L:=L) (fun _ p k => (mated d e p k).1)]; decide
  · rw [Chickadee.no_gap (L:=L) (fun _ p k => (mated d e p k).2.1)]; decide
  rw [Chickadee.no_gap (L:=L) (fun _ p k => (mated d e p k).2.2)]; decide

end Ternary.Starling
