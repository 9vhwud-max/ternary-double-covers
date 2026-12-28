import Ternary.MotacillaField

/-! The admissible flags reflect actual pair projections. -/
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
def Field.axisAt (D : Field δ₀) : Pos → I
  | .S => D.s
  | .T => D.t
  | .J => D.j
  | .A => D.a
  | .B => D.b
  | .C => D.c

def Field.word (D : Field δ₀) (x : Box 6) : Row6 :=
  ⟨bit x D.s,bit x D.t,bit x D.j,bit x D.a,bit x D.b,bit x D.c⟩

theorem Field.order (D : Field δ₀) : Six D.s D.t D.j D.a D.b D.c := by
  obtain ⟨sa,sb,sc,st,sj,ab,ac,at',aj,bc,bt,bj,ct,cj,tj,r⟩ := D.fst.sep
  refine ⟨st,sj,sa,sb,sc,tj,at'.symm,bt.symm,ct.symm,
    aj.symm,bj.symm,cj.symm,ab,ac,bc,?_⟩
  intro i
  rcases r i with l|l|l|l|l|l <;> simp [l]

theorem Field.sep (D : Field δ₀) {k₁ k₂ : Pos} (p : k₁≠k₂) :
    D.axisAt k₁≠D.axisAt k₂ := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,_⟩ := D.order
  cases k₁ <;> cases k₂ <;> simp only [axisAt] <;> first | contradiction | assumption | exact Ne.symm (by assumption)

theorem Field.flag_eq (D : Field δ₀) (x : Box 6) (k : Pos) :
    (D.word x).flag k=bit x (D.axisAt k) := by cases k <;> rfl

theorem Field.size_eq (D : Field δ₀) (x : Box 6) :
    (D.word x).size=pairs x := (D.order.mass x).symm

theorem Field.valid (D : Field δ₀) {x : Box 6} (p : x∈D.L) :
    valid6 δ₀ (D.word x) := by
  rcases flag_alt x D.s with y|y
  · exact .inl y
  rcases (split_hits x D.s D.uv).2 y with u|v
  · have e := accepts D.fst p
    rw [u,Nat.one_mul] at e
    exact .inr (.inl e)
  have e := accepts D.snd p
  rw [v,Nat.one_mul] at e
  right; right
  cases δ₀ <;> exact e

end Ternary.Motacilla
