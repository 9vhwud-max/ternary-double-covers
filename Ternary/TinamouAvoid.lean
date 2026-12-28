import Ternary.TinamouNotch

/-! A fully paired four-face parent avoids the rear diagonal. -/
namespace Ternary.Tinamou
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def Spread (s t j : I) (u v : Letter) (x : Box 6) : Prop :=
  ht x s u=1 ∧ ht x t v=1 ∧ bit x j=1 ∧ back s t j x=3

instance spreadDec (x : Box 6) : Decidable (Spread s t j u v x) := by
  unfold Spread; infer_instance

/-- No rear mask with a pair on the free axis meets a diagonal word. -/
theorem avoids (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x y : Box 6} (p : x∈L)
    (q : Spread s t j u v x) (f : y∈L) (g : ht y s u=1)
    (n : back s t j y=0) (la : ht y a l=1) (rb : ht y b r=1) (zc : ht y c z=1) :
    ht x a l * (ht x b r * ht x c z)=0 := by
  obtain ⟨i,k,m,bx⟩ := q
  obtain ⟨w,jw,cl⟩ := free_letter h d m v
  have m₁ : cell L s t j u v w (pointsAt s t j a l) =
      cell L s t j u v w (fun y => ht y a l * (ht y b r * ht y c z)) := by
    have := per_site h d e l v w
    rw [point_exact h e]
    omega
  have m₂ (o : Box 6) (po : o∈L) : pointsAt s t j a l o ≤
      ht o a l * (ht o b r * ht o c z) ∨ ht o s u=0 := by
    rcases hit_cases o s u with t'|t'
    · exact .inr t'
    left
    by_cases k₀ : back s t j o=0
    · rcases hit_cases o a l with q₀|q₀
      · simp [pointsAt,q₀]
      have r' := determined h d e f g n la rb po t' k₀ q₀
      have z' := determined h d (across_six e) f g n la zc po t' k₀ q₀
      simp [pointsAt,q₀,k₀,r',z',rk,Kestrel.mark]
    simp [pointsAt,rk,Kestrel.mark,k₀]
  have z₀ := Sora.flawless (by
    intro o po
    rcases m₂ o po with k₁|k₁
    · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k₁))
    simp [k₁]) m₁ p
  simpa [i,k,jw,pointsAt,rk,Kestrel.mark,bx,eq_comm] using z₀

end Ternary.Tinamou
