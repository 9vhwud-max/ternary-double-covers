import Ternary.KilldeerCorner

/-! Common points in transverse lines with different hole positions. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem third_letter (v l : Letter) : ∃ y, v≠y ∧ l≠y :=
  (show ∀ v l : Letter, ∃ y, v≠y ∧ l≠y by decide +kernel) v l

theorem missing_one {x : Box 6} (b : bit x t=1) (p : v≠l) :
    1≤ht x t v+ht x t l := by
  have := (split_hits x t p).2 b
  omega

theorem core_meets (d : Slot L true s t j u)
    (f : Slot L true t j s v) (g : Slot L true j s t w)
    {x : Box 6} (p : x∈L) (a : ht x s u=1) (b : back s t j x=0)
    (n : 1≤ht x t v+ht x j w) : core s t j x=1 := by
  obtain ⟨t₁,j₁⟩ := (J_shape d p a).1 b
  have s₁ : bit x s=1 := by
    rcases hit_cases x t v with i|i
    · have y : ht x j w=1 := by have := hit_cases x j w; omega
      rw [back_rot s t j,back_rot t j s] at b
      exact ((J_shape g p y).1 b).1
    rw [back_rot s t j] at b
    exact ((J_shape f p i).1 b).2
  simp [core,heavy,rk,front,t₁,j₁,s₁,b,Kestrel.mark]

theorem both_lines (h : Double L) (d : Slot L true s t j u)
    (q : Slot L true s t j r) (k : weak L s t j u v w=1)
    (a : weak L s t j r l z=1) (p : v≠l) (m : w≠z)
    {i o : Letter} (vi : v≠i) (li : l≠i) (wo : w≠o) (zo : z≠o)
    {x : Box 6} (x₀ : x∈L) (e : ht x s u=1) (f : ht x s r=1)
    (g : back s t j x=0) : ht x t i=1 ∧ ht x j o=1 := by
  have := exact_corner h d k x₀ e g
  have := exact_corner h q a x₀ f g
  obtain ⟨b,c⟩ := (J_shape d x₀ e).1 g
  have := missing_one b p
  have := missing_one c m
  have t' := hit_sum x t
  have j' := hit_sum x j
  rw [Sora.perm3 _ vi li p] at t'
  rw [Sora.perm3 _ wo zo m] at j'
  omega

end Ternary.Killdeer
