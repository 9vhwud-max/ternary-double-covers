import Ternary.KilldeerSeparate

/-! Two integer inequalities on the eighteen possible kinds of front-rear ranks. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Small integers used by the two pointwise bills. Here y is
the bit on s, p is the full front rank, and r the rear rank. -/
def lowFee (y p r k : Nat) : Nat := if y=0 ∧ p≤1 ∧ r=k then 1 else 0
def jointFee (y p r : Nat) := lowFee y p r 2 + if y=1 ∧ r=2 then 2 else 0
def highFee (y p r : Nat) := if y=0 ∧ r=3 then 1+(if p=0 then 1 else 0) else 0
def firstFee (p r : Nat) : Nat := if p=0 ∧ r=1 then 1 else 0

def Valid (y p r : Nat) :=
  y≤1 ∧ y≤p ∧ p≤y+2 ∧ r≤3 ∧
  (y=1 → (r=0 → p=3) ∧ (r=1 ∨ r=2 → p=1))

def Large (y p r : Nat) : Prop :=
  2*2^(p+r)+26*p+9*y+17*r+9*lowFee y p r 1+11*lowFee y p r 2+
    2*jointFee y p r+9*highFee y p r+26*Kestrel.mark (p+r) 6 ≤
    2+29*((p+r)+Kestrel.mark (p+r) 5+4*Kestrel.mark (p+r) 6)+
    14*(Kestrel.mark p 3*Kestrel.mark r 0)

def Little (y p r : Nat) : Prop :=
  p+y+lowFee y p r 2+highFee y p r+lowFee y p r 1+firstFee p r ≤
    2+Kestrel.mark (p+r) 5+2*Kestrel.mark (p+r) 6+
      2*(Kestrel.mark p 3*Kestrel.mark r 0)

theorem numeric {y p r : Nat} (z : Valid y p r) : Large y p r ∧ Little y p r := by
  have a : ∀ (b : Fin 2) (c d : Fin 4),
      Valid b.val c.val d.val → Large b.val c.val d.val ∧ Little b.val c.val d.val := by
    unfold Valid Large Little
    decide +kernel
  have h := z
  unfold Valid at h
  exact a ⟨y,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩ z

theorem valid_entry (d : Band L s t j α) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) :
    Valid (bit x s) (front s t j x) (back s t j x) := by
  have := bits x s; have := bits x t; have := bits x j; have := back_cap e x
  unfold Valid front
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro n
  obtain ⟨u,k,r⟩ := band_hits x n α
  have := J_shape (d u k) p r
  omega

theorem combine (e : Six s t j a b c) (x : Box 6) :
    front s t j x + back s t j x = pairs x := by
  rw [back_eq e,e.mass]
  unfold front; omega

end Ternary.Goldfinch
