import Ternary.PalmchatDichotomy

/-! The four cross prices, each evaluated on nine children. -/
namespace Ternary.Groundjay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
/-- The point-line price summed over all nine cuts at two distinct axes. -/
def twicePL (k b t : Nat) := (1+b)*Palmchat.fee (k-b) t
def cutPL (L : List (Box 6)) (a t : I) :=
  total L (fun x => twicePL (pairs x) (bit x a) (bit x t))

theorem two_axes (h : Double L) (l : a≠t) : 54≤cutPL L a t := by
  have e (y : Letter) := Palmchat.remaining h y l
  have p := Nat.add_le_add (Nat.add_le_add (e 0) (e 1)) (e 2)
  apply Nat.le_trans p
  apply Nat.le_of_eq
  unfold cutPL cutFee
  rw [← total_plus,← total_plus]
  apply Sora.same; intro x _
  have q : (axis x a).hit 0+(axis x a).hit 1+(axis x a).hit 2=1+bit x a :=
    side_mass _
  rw [← Nat.add_mul,← Nat.add_mul,q]
  rfl

def grid (L : List (Box 6)) (a b t j : I) :=
  cutPL L a t+cutPL L a j+cutPL L b t+cutPL L b j

theorem cross (h : Double L) (f : Six s a b c t j) :
    216≤grid L a b t j := by
  obtain ⟨_,_,_,_,_,_,_,at',aj,_,bt,bj,_⟩ := f
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (two_axes h at') (two_axes h aj))
      (two_axes h bt)) (two_axes h bj)

end Ternary.Groundjay
