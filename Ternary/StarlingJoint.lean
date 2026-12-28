import Ternary.StarlingFlip

/-! Rank five and rank six have the same test on the common diagonal. -/
namespace Ternary.Starling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Actual rear coordinates on the diagonal of the transverse plane. -/
def Diag (L : List (Box 6)) (t j s a b c : I) (v l r z : Letter) :=
  ∀ y∈L, ht y t v=1 → back t j s y=0 → ht y a l=1 →
    ht y b r=1 ∧ ht y c z=1

theorem to_band (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (p : Diag L t j s a b c v l r z) :
    ∃ y∈L, ht y s u=1 ∧ back s t j y=0 ∧ ht y a l=1 ∧ ht y b r=1 ∧ ht y c z=1 := by
  obtain ⟨w,k⟩ := clear_at h d v
  obtain ⟨y,g,i,t',_,by',ay⟩ := from_site h d e k l
  exact ⟨y,g,i,by',ay,p y g t' (by rw [← back_rot s t j]; exact by') ay⟩

theorem local_test (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) {x y : Box 6} (p : x∈L) (sx : ht x s u=1)
    (bx : back s t j x=3) (jk : bit x j=1 ∨ bit x t=1)
    (g : y∈L) (sy : ht y s u=1) (by' : back s t j y=0)
    (la : ht y a l=1) (rb : ht y b r=1) (zc : ht y c z=1) :
    Towhee.flag l (notch x a)+Towhee.flag r (notch x b)+Towhee.flag z (notch x c)=1 := by
  have a₀ := (mark_axis e y).1 by'
  have b₀ := (mark_axis (rearSix (rearSix e)) y).1 by'
  have c₀ := (mark_axis (rearSix e) y).1 by'
  have k := once_any h d e p sx bx jk g sy by'
  rwa [single_flag a₀ la,single_flag b₀ rb,single_flag c₀ zc] at k

theorem joint_test (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (l : Letter) :
    ∃ r z, ∀ x∈L, pairs x=5 ∨ pairs x=6 →
      Towhee.flag l (notch x a)+Towhee.flag r (notch x b)+Towhee.flag z (notch x c)=1 := by
  obtain ⟨r,z,k⟩ := (diagonal h f (cycleSix e) l).2
  refine ⟨r,z,?_⟩
  intro x p q
  have test (u : Letter) (n : u≠α) (sx : ht x s u=1)
      (bx : back s t j x=3) (jk : bit x j=1 ∨ bit x t=1) :
      Towhee.flag l (notch x a)+Towhee.flag r (notch x b)+Towhee.flag z (notch x c)=1 := by
      obtain ⟨y,g,i,by',la,rb,zc⟩ := to_band h (d u n) e (v:=v) (l:=l) (r:=r) (z:=z) k
      exact local_test h (d u n) e p sx bx jk g i by' la rb zc
  rcases q with q|q
  · obtain ⟨bx,w⟩ := five_axes d e p q
    rcases visible h m d f e p q with ⟨u,n,sx⟩|⟨i,jx⟩
    · have := bits x s; have := bits x t; have := bits x j
      exact test u n sx bx (by omega)
    obtain ⟨y,g,ty,by',la⟩ := diagonal_letter h f (cycleSix e) l
    obtain ⟨rb,zc⟩ := k y g ty by' la
    rw [back_rot s t j] at bx
    exact local_test h f (cycleSix e) p i bx (.inr jx) g ty by' la rb zc
  obtain ⟨u,_,n,sx,_,jx,bx⟩ := from_full α e q
  exact test u n sx bx (.inl jx)

end Ternary.Starling
