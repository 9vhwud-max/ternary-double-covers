import Ternary.StarlingJoint

/-! Rank-five and full entries of a colour share a rear mask. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Among occurrences of the given colour count just rank five. -/
def dye (a b : I) (l r : Letter) :=
  shade b r (shade a l (fun x => if pairs x=5 then 1 else 0))

theorem dye_data {x : Box 6} (n : dye a b l r x≠0) :
    dye a b l r x=1 ∧ pairs x=5 ∧ notch x a=l ∧ notch x b=r := by
  by_cases y : notch x a=l <;> by_cases z : notch x b=r <;>
    by_cases g : pairs x=5 <;> simp [dye,shade,y,z,g] at n ⊢

def both (a b : I) (l r : Letter) (x : Box 6) :=
  dye a b l r x + ink a b l r x

theorem both_data {x : Box 6} (n : both a b l r x≠0) :
    both a b l r x=1 ∧ (pairs x=5 ∨ pairs x=6) ∧ notch x a=l ∧ notch x b=r := by
  unfold both at n ⊢
  by_cases p : dye a b l r x=0
  · obtain ⟨u,k,i,j⟩ := ink_data (show ink a b l r x≠0 by omega)
    exact ⟨by omega,.inr k,i,j⟩
  obtain ⟨u,k,i,j⟩ := dye_data p
  exact ⟨by simp [u,ink,shade,k],.inl k,i,j⟩

theorem active_back (d : Band L s t j α) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (n : both a b l r x≠0) : back s t j x=3 := by
  rcases (both_data n).2.1 with q|q
  · exact (five_axes d e p q).1
  exact (full_axes e q).2.2.2

theorem joint_colour (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (q : both a b l r x≠0) :
    Uniform L s t j a b c x (both a b l r) := by
  obtain ⟨_,k,m',n⟩ := both_data q
  refine ⟨active_back d e p q,?_⟩
  intro y g q'
  obtain ⟨y₁,k',m₁,n'⟩ := both_data q'
  refine ⟨y₁,active_back d e g q',m'.trans m₁.symm,n.trans n'.symm,?_⟩
  obtain ⟨i,o,b⟩ := joint_test h m d f (rearSix e) (notch x c)
  have ix := b x p k
  have iy := b y g k'
  apply Classical.byContradiction
  intro a
  simp [Towhee.flag,a,m',n,m₁,n'] at ix iy
  omega

end Ternary.Starling
