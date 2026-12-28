import Ternary.MotacillaFlags

/-! Pull back linear costs to the actual occurrence list. -/
namespace Ternary.Motacilla
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
abbrev Tariff := Row6 → Nat
def Field.pay (D : Field δ₀) (F : Tariff) := total D.L (fun x => F (D.word x))

def layer6 (k : Nat) (w : Row6) := if w.size=k then 1 else 0
def deg6 (i : Pos) (k : Nat) (w : Row6) :=
  if w.size=k ∧ w.flag i=1 then 1 else 0
def joint6 (i j : Pos) (k : Nat) (w : Row6) :=
  if w.size=k ∧ w.flag i=1 ∧ w.flag j=1 then 1 else 0

theorem Field.layer (D : Field δ₀) (k : Nat) : D.pay (layer6 k)=C D.L k := by
  simp only [pay,layer6,D.size_eq,C]

theorem Field.deg (D : Field δ₀) (i : Pos) (k : Nat) :
    D.pay (deg6 i k)=nPair D.L (D.axisAt i) k := by
  simp only [pay,deg6,D.size_eq,D.flag_eq,nPair]
  rfl

theorem Field.joint (D : Field δ₀) (i j : Pos) (k : Nat) :
    D.pay (joint6 i j k)=Thornbill.edge D.L (D.axisAt i) (D.axisAt j) k := by
  simp only [pay,joint6,D.size_eq,D.flag_eq,Thornbill.edge]
  rfl

theorem Field.add (D : Field δ₀) (F G : Tariff) :
    D.pay (fun w => F w+G w)=D.pay F+D.pay G := total_plus _ _ _

theorem Field.mul (D : Field δ₀) (n : Nat) (F : Tariff) :
    D.pay (fun w => n*F w)=n*D.pay F := total_scale _ _ _

end Ternary.Motacilla
