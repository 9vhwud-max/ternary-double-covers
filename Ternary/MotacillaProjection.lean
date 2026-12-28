import Ternary.MotacillaPay

/-! The fixed projected counts at both minimum letters. -/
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
def Row6.child (w : Row6) := w.A+w.B+w.C+w.T+w.J
def projPair (i j : Pos) (w : Row6) :=
  if w.child=2 ∧ w.flag i=1 ∧ w.flag j=1 then 1 else 0
def projLine (i : Pos) (w : Row6) :=
  if w.child=1 ∧ w.flag i=1 then 1 else 0
def lifted (F : Tariff) (w : Row6) := (1+w.S)*F w
def Field.localPay (D : Field δ₀) (u : Letter) (F : Tariff) :=
  total D.L (fun x => ht x D.s u*F (D.word x))

theorem Field.one (D : Field δ₀) (u : Letter) (F : Tariff) :
    D.localPay u F≤D.pay F := by
  apply total_le
  intro x _
  rcases hit_cases x D.s u with y|y <;> simp [y]

theorem Field.two (D : Field δ₀) (F : Tariff) :
    D.localPay D.u F+D.localPay D.v F≤D.pay (lifted F) := by
  unfold localPay pay
  rw [← total_plus]
  apply total_le; intro x _
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (split_hits x D.s D.uv).1

theorem Field.pair_j (D : Field δ₀) :
    24≤D.pay (lifted (projPair .T .J)) := by
  have y := D.two (projPair .T .J)
  have x : D.localPay D.u (projPair .T .J)=12 :=
    D.fst.cost (fun a b c t j => if a+b+c+t+j=2 ∧ t=1 ∧ j=1 then 1 else 0)
  have z : D.localPay D.v (projPair .T .J)=12 := by
    cases δ₀
    · exact D.snd.cost (fun a b c t j => if a+b+c+t+j=2 ∧ t=1 ∧ j=1 then 1 else 0)
    exact D.snd.cost (fun b c a t j => if a+b+c+t+j=2 ∧ t=1 ∧ j=1 then 1 else 0)
  omega

theorem Field.first_pair (D : Field δ₀) :
    D.localPay D.u (projPair .A .B)=4 :=
  D.fst.cost (fun a b c t j => if a+b+c+t+j=2 ∧ a=1 ∧ b=1 then 1 else 0)

theorem Field.pair_a (D : Field false) :
    8≤D.pay (lifted (projPair .A .B)) := by
  have y := D.two (projPair .A .B)
  have := D.first_pair
  have z : D.localPay D.v (projPair .A .B)=4 :=
    D.snd.cost (fun a b c t j => if a+b+c+t+j=2 ∧ a=1 ∧ b=1 then 1 else 0)
  omega

end Ternary.Motacilla
