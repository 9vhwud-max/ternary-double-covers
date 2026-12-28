import Ternary.TowheeInk

/-! A common diagonal fixes the remaining omission. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem test_word (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (l : Letter) :
    ∃ r z, ∀ x∈L, pairs x=6 →
      flag l (notch x a)+flag r (notch x b)+flag z (notch x c)=1 := by
  obtain ⟨r,z,k⟩ := shared h d f e l
  refine ⟨r,z,?_⟩
  intro x p m
  obtain ⟨u,w,y,q⟩ := from_full α e m
  obtain ⟨o,g,i,n,la⟩ := diagonal_letter h (d u y) e l
  obtain ⟨rb,zc⟩ := k u y o g i n la
  have a₀ := (mark_axis e o).1 n
  have b₀ := (mark_axis (rearSix (rearSix e)) o).1 n
  have c₀ := (mark_axis (rearSix e) o).1 n
  have := once h (d u y) e p q g i n
  rwa [single_flag a₀ la,single_flag b₀ rb,single_flag c₀ zc] at this

theorem absent (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (l : Letter) :
    ∃ r, total L (ink a b l r)=0 := by
  obtain ⟨r,_,w⟩ := test_word h d f e l
  refine ⟨r,Sora.vanish ?_⟩
  intro x p
  apply Classical.byContradiction
  intro g
  obtain ⟨_,k,n,m⟩ := ink_data g
  have y := w x p k
  simp [n,m,flag] at y
  omega

theorem common_third (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (q : ink a b l r x≠0) :
    Uniform L s t j a b c x (ink a b l r) := by
  obtain ⟨_,k,m,n⟩ := ink_data q
  refine ⟨(full_axes e k).2.2.2,?_⟩
  intro y g q'
  obtain ⟨y₁,k',m',n'⟩ := ink_data q'
  refine ⟨y₁,(full_axes e k').2.2.2,m.trans m'.symm,n.trans n'.symm,?_⟩
  obtain ⟨i,o,b⟩ := test_word h d f (rearSix e) (notch x c)
  have ix := b x p k
  have iy := b y g k'
  apply Classical.byContradiction
  intro a
  simp [flag,a,m,n,m',n'] at ix iy
  omega

end Ternary.Towhee
