import Ternary.BrolgaFlags

/-! Joint holes on the three pair lines and their common cell. -/
namespace Ternary.Brolga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def Nest.single (D : Nest) (k : Nat) :=
  cutFee D.L D.s D.u (rk D.s D.t D.j k)

def Nest.along (D : Nest) (k : Nat) :=
  cutFee D.L D.s D.u (fun x => ht x D.t D.v*rk D.s D.t D.j k x)

def Nest.common (D : Nest) (k : Nat) :=
  Kestrel.count D.L D.s D.t D.j k D.u D.v D.w

def Nest.hole (D : Nest) := weak D.L D.s D.t D.j D.u D.v D.w
def Nest.bend (D : Nest) := sum3 (weak D.L D.s D.t D.j D.u D.v)
def Nest.bends (D : Nest) := D.bend+D.next.bend+D.next.next.bend

theorem Nest.single_eq (D : Nest) :
    D.single 1=3 ∧ D.single 2=4 ∧ D.single 3=22 := by
  obtain ⟨a,b,c,f⟩ := D.one
  simp only [single,cutFee,rk,J_back f]
  exact ⟨f.cost (fun a b c _ _ => Kestrel.mark (a+b+c) 1),
    f.cost (fun a b c _ _ => Kestrel.mark (a+b+c) 2),
    f.cost (fun a b c _ _ => Kestrel.mark (a+b+c) 3)⟩

theorem Nest.common_eq (D : Nest) :
    D.common 1=3*D.hole ∧ D.common 2=4*D.hole ∧ D.common 3+2*D.hole=6 := by
  obtain ⟨_,p,q⟩ := alternative D.cov D.one D.v D.w
  exact ⟨p,q,high_count D.cov D.one D.order D.v D.w⟩

theorem Nest.next_hole (D : Nest) : D.next.hole=D.hole := by
  have x : D.next.common 1=D.common 1 := by
    unfold common Kestrel.count Kestrel.cell rk
    apply Sora.same; intro x _
    change ht x D.t D.v * (ht x D.j D.w * (ht x D.s D.u *
      Kestrel.mark (D.next.r x) 1)) =
      ht x D.s D.u * (ht x D.t D.v * (ht x D.j D.w * Kestrel.mark (D.r x) 1))
    rw [D.rot]; ac_rfl
  have := D.common_eq
  have := D.next.common_eq
  omega

theorem Nest.hole_le (D : Nest) : 3*D.hole ≤ D.bends := by
  have q (E : Nest) : E.hole ≤ E.bend := by
    unfold hole bend sum3
    rcases three_letters E.w with y|y|y <;> rw [y] <;> omega
  have t := q D.next; have j := q D.next.next
  rw [D.next_hole] at t
  rw [D.next.next_hole,D.next_hole] at j
  have := q D
  unfold bends
  omega

end Ternary.Brolga
