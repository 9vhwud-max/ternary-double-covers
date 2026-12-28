import Ternary.PuffinTiles

/-! Row and column witnesses determine the two transverse omissions. -/
namespace Ternary.Puffin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y δ ε : Letter}

theorem across_tile (e : Six s t j a b c)
    (vk : v≠k) (vo : v≠o) (ko : k≠o)
    (p : cell L s t j α k δ (ink a b l r)=total L (ink a b l r))
    (q : cell L s t j α o ε (ink a b l r)=0)
    (n : 1≤strip L s t α o (ink a b l r)) :
    Tile L s t j a b α l r v ε := by
  obtain ⟨x,px,fx,ox⟩ := some_strip n
  obtain ⟨i,z,_⟩ := ink_data (Nat.ne_of_gt fx)
  obtain ⟨sx,tx,_⟩ := forced_cell px i p
  obtain ⟨_,bt,bj,_⟩ := full_axes e z
  refine ⟨x,px,i,sx,third_notch bt tx ox vk vo ko,unique_notch bj ?_⟩
  rcases hit_cases x j ε with g|g
  · exact g
  have := term_cell px sx ox g (ink a b l r)
  omega

theorem toward_tile (e : Six s t j a b c)
    (δε : δ≠ε) (δy : δ≠y) (εy : ε≠y)
    (p : cell L s t j α k δ (ink a b l r)=total L (ink a b l r))
    (q : cell L s t j α o ε (ink a b l r)=0)
    (n : 1≤strip L s j α ε (ink a b l r)) :
    Tile L s t j a b α l r o y := by
  obtain ⟨x,px,fx,ex⟩ := some_strip n
  obtain ⟨i,z,_⟩ := ink_data (Nat.ne_of_gt fx)
  obtain ⟨sx,_,dx⟩ := forced_cell px i p
  obtain ⟨_,bt,bj,_⟩ := full_axes e z
  refine ⟨x,px,i,sx,unique_notch bt ?_,third_notch bj dx ex δy.symm εy.symm δε⟩
  rcases hit_cases x t o with g|g
  · exact g
  have := term_cell px sx g ex (ink a b l r)
  omega

end Ternary.Puffin
