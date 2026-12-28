import Ternary.PrionbirdAccounts

/-! The two integer thresholds: 28 and 43. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem Hinge.mixed216 (D : Hinge) :
    216≤stripe D.L D.t D.j D.b+stripe D.L D.t D.j D.c := by
  obtain ⟨_,_,_,_,_,_,_,tb,tc,_,jb,jc,_⟩ := D.order
  exact Nat.add_le_add (Nat.add_le_add (two_axes D.cov tb) (two_axes D.cov jb))
    (Nat.add_le_add (two_axes D.cov tc) (two_axes D.cov jc))

theorem Hinge.strength (D : Hinge) (m : D.L.length=78) :
    96≤jSum D.L D.t D.j := by
  have ⟨l,r,_,_⟩ := D.off m
  rw [depth_eq,total_plus,total_const] at l r
  unfold jSum Goldfinch.S
  omega

theorem Hinge.first (D : Hinge) (m : D.L.length=78) :
    28≤C D.L 5+2*C D.L 6 := by
  have k := D.account1
  have := D.rear
  have := D.rev.rear
  have := D.four
  have := D.restLow
  have := D.rev.restLow
  have := D.mixed216
  have := centre_rate D.cov D.b
  have := centre_rate D.cov D.c
  have := Palmchat.lower_PL D.L D.cov
  have := (floor754 D.cov m).2
  omega

theorem Hinge.second (D : Hinge) (m : D.L.length=78) :
    43≤C D.L 5+4*C D.L 6 := by
  have k := D.account2
  have := D.rear
  have := D.rev.rear
  have := D.four
  have := D.restLow
  have := D.rev.restLow
  have := D.mixed216
  have := D.both_missed
  have := D.high m
  have := D.strength m
  have := centre_cut D.cov D.b
  have := centre_cut D.cov D.c
  have := Palmchat.lower_PL D.L D.cov
  have z : total D.L (fun x => 2^pairs x)=1458 := volume D.cov
  have := (floor754 D.cov m).2
  omega

end Ternary.Prionbird
