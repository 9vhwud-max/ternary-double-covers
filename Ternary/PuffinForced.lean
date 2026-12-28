import Ternary.PuffinFrame

/-! The four transverse footprints in every two-plus-one configuration. -/
namespace Ternary.Puffin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y δ ε : Letter}

theorem forced_frame (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (vk : v≠k) (vo : v≠o) (ko : k≠o) :
    ∃ δ ε y l r w z, Frame L s t j a b α v k o δ ε y l r w z := by
  obtain ⟨l,r,δ,p,p'⟩ := double_site h m d f e vk.symm
  obtain ⟨w,z,ε,q,q'⟩ := double_site h m d f e vo.symm
  obtain ⟨n,de⟩ := distinct_sites h m d f e vk vo ko p q
  obtain ⟨y,dy,ey⟩ := third_letter δ ε
  obtain ⟨av,ao⟩ := half_frame h m d f e vk vo ko de dy ey p q
  obtain ⟨bv,bk⟩ := half_frame h m d f e vo vk ko.symm de.symm ey dy q p
  exact ⟨δ,ε,y,l,r,w,z,vk,vo,ko,de,dy,ey,n,p,q,p',q',av,ao,bv,bk⟩

end Ternary.Puffin
