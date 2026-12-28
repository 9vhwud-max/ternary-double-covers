import Ternary.BrolgaCount

/-! The selected cut has rear point-line price 62. -/
namespace Ternary.Partridge
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Point-line price summed over the three rear axes. -/
def rearPL (k r : Nat) := (3-r)*pointLine k+2*r*pointLine (k-1)

def mix (q r : Nat) :=
  (3-q)*rearPL (q+r) r+2*q*rearPL (q+r-1) r

def lowR (k r : Nat) := (3-r)*low5 k+2*r*low5 (k-1)
def reserve (k r : Nat) :=
  r+(if k=5 then 3-r else 0)+(if k=6 then 2 else 0)
def cap6 (k : Nat) := k+(if k=5 then 1 else 0)+(if k=6 then 4 else 0)

def restPrice (s t j : I) := fun x => rearPL (outsideRank s x) (back s t j x)

theorem to_three (x : Box 6) (a b c : I) (k : Nat) :
    rearPL k (bit x a+bit x b+bit x c)=
      Palmchat.fee k (bit x a)+Palmchat.fee k (bit x b)+Palmchat.fee k (bit x c) := by
  rcases flag_alt x a with u|u <;> rcases flag_alt x b with v|v <;>
    rcases flag_alt x c with w|w <;>
    simp [rearPL,Palmchat.fee,u,v,w] <;> omega

theorem rest62 (d : Slot L true s t j u) :
    cutFee L s u (restPrice s t j)=62 := by
  obtain ⟨a,b,c,f⟩ := d
  have k (x : Box 6) : outsideRank s x =
      bit x a+bit x b+bit x c+bit x t+bit x j := by
    have := f.sep.mass x
    unfold outsideRank; omega
  simp only [restPrice,cutFee,k,J_back f]
  exact f.cost (fun a b c t j => rearPL (a+b+c+t+j) (a+b+c))

end Ternary.Partridge
