import Ternary.CaciqueTwo

/-! Every row has the colour but no rank-five parent can supply it. -/
namespace Ternary.Seriema
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem no_five (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2)
    {x : Box 6} (g : x∈L) (ax : notch x a=l) (bx : notch x b=r)
    (q : pairs x=5) : False := by
  have z (i : I) (w : bit x i=0) (n : total L (hue a b i l r)≤0) : False := by
    have k := Sora.term g (hue a b i l r)
    have : hue a b i l r x=1 := by simp [hue,shade,ax,bx,Chough.gap,q,w]
    omega
  have y := (five_axes d e g q).2
  rcases flag_alt x s with b₀|b₀
  · apply z s b₀
    have k := one_fee h m d f e e (fun l r y u => (every_letter h m d f e y u).1)
      (hue_apart h m d f e s) l r
    simp [Towhee.used,p] at k
    omega
  rcases flag_alt x t with b₁|b₁
  · apply z t b₁
    have k := one_fee h m d f e (cycleSix e)
      (fun l r y u => (every_letter h m d f e y u).2.1)
      (fun l r => Starling.rotate (hue_apart h m d f e t l r)) l r
    simp [Towhee.used,p] at k
    omega
  exact z j (by omega) (Nat.le_of_eq (no_dye_j h m d f e p))

theorem outside_mask (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) (uα : u≠α) (o : Letter) :
    ∃ x∈L, Spread s t j u o x ∧ notch x a=l ∧ notch x b=r := by
  have j₀ := colour_row h (d u uα) e o l r
  rw [panel_positive h (d u uα) e (every_letter h m d f e p u).1] at j₀
  obtain ⟨x,g,n⟩ := obtain_point (Nat.lt_of_lt_of_eq (show 0<1 by decide) j₀.symm)
  obtain ⟨ax,bx,k,_⟩ := tint (Nat.ne_of_gt n)
  have z : Spread s t j u o x := by simpa [Tinamou.chosen] using k
  exact ⟨x,g,z,ax,bx⟩

end Ternary.Seriema
