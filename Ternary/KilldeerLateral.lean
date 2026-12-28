import Ternary.KilldeerAligned

/-! Only six core parents can meet the unselected first letter. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem first_all (h : Double L) (d : Slot L true s t j u)
    (f : Slot L true t j s v) (g : Slot L true j s t w)
    (k : weak L s t j u l z=1) (p : v≠l) (m : w≠z) :
    cutFee L s u (core s t j)=12 := by
  refine Eq.trans ?_ (J_numbers d).2.2.2
  unfold cutFee
  apply Sora.same
  intro x x₀
  rcases hit_cases x s u with a|a
  · unfold ht at a; simp [a]
  by_cases b : back s t j x=0
  · obtain ⟨b₁,b₂⟩ := (J_shape d x₀ a).1 b
    have := no_corner h d k x₀ a b
    have := missing_one b₁ p
    have := missing_one b₂ m
    have e := core_meets d f g x₀ a b (by omega)
    simp [rk,Kestrel.mark,e,b]
  simp [core,rk,Kestrel.mark,b]

theorem transverse_all (d : Band L s t j α)
    (f : Slot L true t j s v) {x : Box 6} (p : x∈L)
    (y : ht x t v=1) (e : back s t j x=0) : core s t j x=1 := by
  have a := (J_shape f p y).1
  rw [← back_rot s t j] at a
  obtain ⟨b,c⟩ := a e
  obtain ⟨u,l,i⟩ := band_hits x c α
  have w := ((J_shape (d u l) p i).1 e).1
  simp [core,heavy,rk,front,b,c,w,e,Kestrel.mark]

theorem core_twice (L : List (Box 6)) (s t j : I) :
    sum3 (fun u => cutFee L s u (core s t j))=2*total L (core s t j) := by
  unfold cutFee
  rw [Sora.sum3tot,← total_scale]
  apply congrArg (total L)
  funext x
  change sum3 (fun u => ht x s u * core s t j x) = _
  rw [Kestrel.sum_right,hit_sum]
  by_cases p : core s t j x=1
  · rw [(core_data p).1]
  have y : core s t j x=0 := by
    unfold core heavy rk Kestrel.mark at p ⊢
    by_cases a : front s t j x=3 <;> by_cases b : back s t j x=0 <;>
      simp [a,b] at p ⊢
  simp [y]

theorem outside_six (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (g : Slot L true j s t w) (e : Six s t j a b c) :
    cutFee L s α (core s t j)≤6 := by
  obtain ⟨u,r,n,y,p⟩ := Sora.other α
  obtain ⟨l,z,i,o,k,q⟩ := alignment h m d f g n y p e
  have x := core_twice L s t j
  rw [Sora.perm3 _ n y p,first_all h (d u n) f g k i o,
    first_all h (d r y) f g q i o] at x
  have := aligned_bound h d f e n y p k q
  omega

end Ternary.Killdeer
