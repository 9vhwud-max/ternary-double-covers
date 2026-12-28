import Ternary.PuffbirdColumns

/-! The simultaneous charges contradict the table by 24 units. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem impossible (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c)
    (jj : ¬Ready L j) (aa : ¬Ready L a) (bb : ¬Ready L b) (cc : ¬Ready L c) :
    False := by
  obtain ⟨k,o,kv,ov,ko⟩ := Sora.other v
  obtain ⟨δ,ε,y,l,r,w,z,q⟩ := forced_frame h m d f e kv.symm ov.symm ko
  have z₀ := certificate h m d f e y
  obtain ⟨ps,pt⟩ := both_bills d f
  obtain ⟨ys,yt⟩ := columns h d f e y
  obtain ⟨cs,ct⟩ := joints h m d f e y
  rw [ps,pt,ys,yt,cs,ct,m,(all_paid h m d f e).1] at z₀
  have := rear_pairs h m e aa bb cc
  have := global_low h
  have := last_s h m d
  have := quiet_pairs h m jj
  have := unmarked h (s:=j) (u:=y) (fun n => jj ⟨y,n⟩)
  have := off_low h t v
  have := off_low h j y
  have := (Starling.four h m d f e).2.1
  have := two_escapes h m d f e
  have := twice_paid h m d f e q
  have := double_demand h e q
  omega

end Ternary.Puffbird
