import Ternary.BellbirdMissing

/-! The total number of pairs outside a doubled direction. -/
namespace Ternary.Bellbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem wide (h : Double L) (m : L.length=78) (p : 2≤many L s) (d : Twin L s α) :
    240≤width L s ∧ width L s≤241 ∧ 255≤width L s+2*C L 6 ∧ 7≤C L 6 := by
  obtain ⟨u,o⟩ := any_other α
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h (d u o)
  have v := widths f.sep L
  obtain ⟨sa,sb,sc,st,sj,_,_,_,_,_,_,_,_,_,_,q⟩ := f.sep
  have z (i : I) (e : s≠i) : 126≤depth L i :=
    quiet_depth h (fun r => e (isolated h m p i r).symm)
  have := z a sa; have := z b sb; have := z c sc
  have := z t st; have := z j sj
  have w := Curlew.six L h
  change Skylark.W L + 25 ≤ 10*L.length at w
  have := Grouse.at_least h m s
  have := width_eq L s
  obtain ⟨i,k,n⟩ := missing h d
  have e := axis_price h i
  rw [n] at e
  rcases q i with r|r|r|r|r|r
  · exact False.elim (k r.symm)
  all_goals rw [r] at e; omega

end Ternary.Bellbird
