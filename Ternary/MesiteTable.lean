import Ternary.MesiteDegree

/-! High ranks pay also for the twenty-four projected fours. -/
namespace Ternary.Mesite
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
def fourFee (k : Nat) := if k=4 then 1 else 0

def hiCost (s t j : I) (α : Letter) (x : Box 6) :=
  Chough.bar t 4 x+Chough.bar t 5 x+Chough.bar t 6 x+
  Chough.bar j 4 x+Chough.bar j 5 x+Chough.bar j 6 x+
  2*(Chough.bar s 4 x+Chough.bar s 5 x+Chough.bar s 6 x)+
  Puffbird.rest s α x*fourFee (outsideRank s x)

def allowedHigh (p y q r : Nat) :=
  (0<1+p-y → (r=0 → q=2) ∧ (r=1 ∨ r=2 → q=0))

def single (k i b : Nat) := if k=i ∧ b=1 then 1 else 0

def high (k b : Nat) := single k 4 b+single k 5 b+single k 6 b

def ceiling (k p : Nat) :=
  2*(if k=4 then 1 else 0)+5*single k 5 p+
    2*(if k=5 ∧ p=0 then 1 else 0)+4*(if k=6 then 1 else 0)

theorem high_table :
    ∀ (p y t j : Fin 2) (r : Fin 4), allowedHigh p y (t.val+j.val) r →
    let k := p.val+t.val+j.val+r.val
    high k t+high k j+2*high k p+(1+p.val-y.val)*fourFee (k-p.val)≤ceiling k p := by
  unfold allowedHigh
  decide +kernel

end Ternary.Mesite
