import Ternary.ChickadeeAligned

/-! A surcharge for the two unpaired J positions. -/
namespace Ternary.Chickadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


/-- Surcharge on the two unpaired J columns. -/
def toll (r q : Nat) := if q=0 then 6-r else 0

def fare (r q : Nat) := 2*(r+3*q) + toll r q

def bill (s t j : I) (x : Box 6) :=
  fare (back s t j x) (bit x t+bit x j)

def changeFee (s t j : I) (x : Box 6) :=
  (1-bit x s) * toll (back s t j x) (bit x t+bit x j)

def saved (L : List (Box 6)) (s t j : I) := total L (changeFee s t j)

theorem saved_swap (L : List (Box 6)) (s t j : I) :
    saved L s t j = saved L s j t := by
  apply congrArg (total L); funext x
  unfold changeFee back front
  rw [Nat.add_assoc,Nat.add_comm (bit x t) (bit x j),← Nat.add_assoc]

theorem fare_plane (d : Slot L true s t j u) :
    cutFee L s u (bill s t j) = 485 := by
  obtain ⟨a,b,c,f⟩ := d
  simp only [cutFee,bill,J_back f]
  exact f.cost (fun a b c t j => fare (a+b+c) (t+j))

theorem charge {r q e : Nat} (rc : r≤3) (qc : q≤2)
    (lo : r=0 → q=2) (mid : r=1 ∨ r=2 → q=0) (flag : e=0 ∨ e=1) :
    (1+e)*fare r q =
      2*r+6*q+6*(if e+q+r=6 then 1 else 0)+12*e+(1-e)*toll r q := by
  rcases flag with rfl|rfl <;>
    simp only [fare,toll,Nat.zero_add,Nat.one_mul,Nat.sub_zero,Nat.sub_self,
      Nat.zero_mul] <;> split <;> split <;> omega

end Ternary.Chickadee
