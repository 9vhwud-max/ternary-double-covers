import Ternary.GoldfinchHigh

/-! The major bill forces equality in the rank account. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem mass (m : L.length=78) (e : Six s t j a b c) :
    S L s+78=depth L s ∧
    P L s t j+234=depth L s+depth L t+depth L j ∧
    R L s t j+234=depth L a+depth L b+depth L c ∧
    P L s t j+R L s t j=total L pairs ∧
    account L=468+total L pairs+C L 5+4*C L 6 := by
  have k : P L s t j+R L s t j=total L pairs := by
    unfold P R
    rw [← total_plus]
    exact Sora.same (fun x _ => combine e x)
  refine ⟨?_,?_,?_,k,?_⟩
  · rw [depth_eq,total_plus,total_const,m]
    unfold S; omega
  · unfold P front
    simp only [depth_eq,total_plus,total_const,m]
    omega
  · unfold R
    rw [show back s t j=(fun x => bit x a+bit x b+bit x c) from funext (back_eq e)]
    simp only [depth_eq,total_plus,total_const,m]
    omega
  unfold account Skylark.W
  rw [total_plus,total_const,m]

theorem tally {s p r h b₁ b₂ d g z k f : Nat}
    (S : 46≤s) (T : 140≤p) (K : p+r=k) (R : 284≤k) (G : 189≤r+6*g)
    (J : 71≤s+h+2*g) (H : 10≤h) (B₁ : 6≤b₁) (B₂ : 8≤b₂) (D : 16≤d)
    (Z : z≤15) (F : k+f+4*g≤329)
    (Y : 2*1458+26*p+9*s+17*r+9*b₁+11*b₂+2*d+9*h+26*g ≤
          2*78+29*(k+f+4*g)+14*z) :
    k+f+4*g=329 := by
  by_cases u : 8≤g <;> omega

theorem equality (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c) :
    C L 0=0 ∧ C L 1=3 ∧ C L 2=11 := by
  obtain ⟨u,r,n,y,o⟩ := Sora.other α
  obtain ⟨l,z,_,_,k,q⟩ := alignment h m d f g n y o e
  obtain ⟨s',p',r',k',a'⟩ := mass m e
  obtain ⟨b₁,b₂⟩ := marked_totals h m d f g e
  have t := major h d e
  rw [m] at t
  have := high_next f g e; have := axis_price h s
  have := (front_minimum h m d e).1
  have := at_least h m s; have := raised h d e
  have := (Chough.limit h).1
  have zz := tally (s:=S L s) (g:=C L 6) (f:=C L 5) (by omega) (by omega) k' (floor752 h m).2 (by omega)
    (by omega) (high_first f) b₁ b₂ (four_cost h m d f g e)
    (aligned_bound h d f e n y o k q) (by omega) t
  exact (Chough.limit h).2 (by omega)

end Ternary.Goldfinch
