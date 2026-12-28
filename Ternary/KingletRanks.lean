import Ternary.KingletFloor

/-! Determine all seven rank counts under the doubled-axis hypothesis. -/
namespace Ternary.Kinglet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem price27 (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (d : Band L s t j α) (e : Six s t j a b c) :
    27≤C L 5+2*C L 6 := by
  have := mask_floor h m p d e
  obtain ⟨x,y,z,l,q⟩ := small_costs h m p e
  have := sum_K d e
  have := twice_plane h d
  have := last_s h m d
  have := lower_PL L h
  omega

theorem equality78 (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    Chough.account L=797 ∧ Skylark.W L=754 ∧ C L 5=11 ∧ C L 6=8 := by
  obtain ⟨α,t,j,d⟩ := Groundjay.aligned h m p
  obtain ⟨u,l⟩ := any_other α
  obtain ⟨a,b,c,f⟩ := d u l
  have e := J_order f.sep
  have := price27 h m p d e
  have := mask_floor h m p d e
  have := (doubled_cost h m p).2.1
  have k := (Chough.limit h).1
  unfold Chough.account at k ⊢
  omega

theorem ranks78 (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    C L 0=0 ∧ C L 1=3 ∧ C L 2=11 ∧ C L 3=22 ∧
    C L 4=23 ∧ C L 5=11 ∧ C L 6=8 := by
  obtain ⟨y,w,f,g⟩ := equality78 h m p
  obtain ⟨a,b,c⟩ := (Chough.limit h).2 (by omega)
  have := size6 L
  have := vol6 h
  omega

end Ternary.Kinglet
