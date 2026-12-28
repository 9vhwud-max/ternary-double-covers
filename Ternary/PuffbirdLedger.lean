import Ternary.PuffbirdFlags

/-! From six bits to sums on the original list. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- Abbreviations for the sums in the certificate. -/
def basePay (L : List (Box 6)) := total L (fun x => basic (pairs x))
def atLetter (L : List (Box 6)) (s : I) (u : Letter) :=
  total L (fun x => ht x s u)
def offPrice (L : List (Box 6)) (s : I) (u : Letter) :=
  total L (fun x => rest s u x*pointLine (pairs x-bit x s))
def capacityD (L : List (Box 6)) (s t j : I) (α v y : Letter) :=
  total L (fun x => demandD (ht x s α) (bit x t) (ht x t v) (bit x j)
    (ht x j y) (back s t j x))

def onTwo (L : List (Box 6)) (s : I) (α : Letter) (F : Weight) :=
  total L (fun x => rest s α x*F x)

def fixedS (s t j : I) : Weight := fun x => billS (back s t j x)
def fixedT (s t j : I) : Weight := fun x => billT (bit x s) (bit x j) (back s t j x)
def colS (s t j : I) (y : Letter) : Weight := fun x => ht x j y*spareS (back s t j x)
def colT (s t j : I) (y : Letter) : Weight := fun x => ht x j y*spareT (back s t j x)
def meetCell (s t j : I) (v y : Letter) : Weight :=
  fun x => ht x t v*(ht x j y*meetOne (back s t j x))
def meetRow (s t j : I) (v : Letter) : Weight :=
  fun x => ht x t v*meetAll (back s t j x)

theorem turn (s t j : I) (α v y : Letter) (x : Box 6) :
    edgeM (bit x s) (ht x s α) (bit x t) (ht x t v) (bit x j)
      (ht x j y) (back s t j x) = exchange s t j α v y x := by
  unfold Seriema.exchange Cacique.escape edgeM edgeE
  rw [flip_back s j t]

theorem gap_t (x : Box 6) (t : I) :
    (if bit x t=0 ∧ pairs x=5 then 1 else 0) = Chough.gap t 5 x := by
  simp only [Chough.gap,and_comm]

end Ternary.Puffbird
