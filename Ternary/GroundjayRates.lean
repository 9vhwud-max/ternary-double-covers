import Ternary.GroundjayAxes

/-! Centre and remaining-letter charges in the exchange. -/
namespace Ternary.Groundjay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
def low5 (k : Nat) := if k=0 then 15 else if k=1 then 14 else if k=2 then 6 else 0
def high5 (k : Nat) := if k=0 then 15 else if k=1 then 14 else if k=2 then 12
  else if k=3 then 8 else 0
def centreCost (L : List (Box 6)) (c : I) :=
  total L (fun x => (1+bit x c)*low5 (pairs x-bit x c))

theorem low5_price (B : List (Box 5)) (h : Double B) :
    90≤total B (fun x => low5 (pairs x)) := by
  rw [sum5 B low5]
  have k : 90≤15*C B 0+14*C B 1+6*C B 2 :=
    Hazel.pair_price (by decide) h
  simpa [low5] using k

theorem high5_price (B : List (Box 5)) (h : Double B) :
    266≤total B (fun x => high5 (pairs x)) := by
  rw [sum5 B high5]
  have k : 266≤15*C B 0+14*C B 1+12*C B 2+8*C B 3 :=
    Canary.five B h
  simpa [high5] using k

theorem centre_rate (h : Double L) (c : I) : 270≤centreCost L c :=
  lift_rank low5 low5_price h c

theorem spare_rate (h : Double L) (s : I) (α : Letter) :
    266≤cutFee L s α (Bellbird.atRank s high5) := by
  rw [by_rank]
  exact high5_price _ (restrict_double h s α)

end Ternary.Groundjay
