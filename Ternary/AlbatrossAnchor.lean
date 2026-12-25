import Ternary.AlbatrossSeen

/-! A minimum section at the centre forces an isolated fourfold pair. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
structure Anchor (x : Ten) : Prop where
  fee : price x=32 ∨ 40≤price x
  whole : x.e≠1 ∧ x.f≠1 ∧ x.g≠1
  edge : price x=32 → x.e+x.f+x.g=4 ∧ (x.e=4 ∨ x.f=4 ∨ x.g=4)

theorem at_center {A : List (Box 4)} {a b c d : Fin 4}
    (h : Double A) (e : C A 0=2) (f : Joint.Frame a b c d)
    (z : card1 (label A a b c d)=0) : Anchor (label A a b c d) := by
  have y := paid h e f
  have r := labelled A f
  have ⟨ab,ac,ad,bc,bd,cd,_⟩ := f
  have k := z
  change Xi A a+Xi A b+Xi A c+Xi A d=0 at k
  have n (i j : Fin 4) (ij : i≠j) (hi : Xi A i=0) (hj : Xi A j=0) :=
    Wren.no_lone_pair h (by omega) ij hi hj
  have x₁ := n a b ab (by omega) (by omega)
  have x₂ := n a c ac (by omega) (by omega)
  have x₃ := n a d ad (by omega) (by omega)
  refine ⟨by omega,⟨x₁,x₂,x₃⟩,?_⟩
  intro t
  have fee : 7*C A 0+6*C A 1+4*C A 2=46 := by
    unfold price at t; rw [r.1,r.2] at t; omega
  have four := ((Zinc.pattern h f fee (.inl e)).1 e).2
  refine ⟨four,?_⟩
  change Xij A a b=4 ∨ Xij A a c=4 ∨ Xij A a d=4
  have s := Zinc.allowed h (by omega) f
  simp only [Zinc.filter,Bool.and_eq_true] at s
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨u,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := s
  unfold Xylem.spare at u
  replace u := of_decide_eq_true u
  apply Classical.byContradiction
  intro q
  have small (p : Nat) (v : p≤2) : Wren.room 2 0 0 p=0 := by
    unfold Wren.room; split <;> omega
  rw [e,show Xi A a=0 by omega,show Xi A b=0 by omega,
    show Xi A c=0 by omega,show Xi A d=0 by omega,
    small _ (show Xij A a b≤2 by omega),small _ (show Xij A a c≤2 by omega),
    small _ (show Xij A a d≤2 by omega)] at u
  omega

def Quart (x : Ten) : Prop := x.e=0 ∧ x.f=0 ∧ x.g=4

theorem one_quart {x y z : Ten} (m : Anchor x) (n : Anchor y) (o : Anchor z)
    (a : x.e+y.e+z.e≤4) (b : x.f+y.f+z.f≤3) (c : x.g+y.g+z.g=8)
    (d : y.g≤4) (e : z.g≤4) (t : price x=32) :
    Quart x ∨ Quart y ∨ Quart z := by
  obtain ⟨p,k⟩ := m.edge t
  have := n.whole.2.1
  have := o.whole.2.1
  unfold Quart
  omega

theorem find_quart {p q x y z : Ten} (j : Join p q x y z)
    (r : Anchor x) (u : Anchor y) (v : Anchor z)
    (m : price p+2*price q=112)
    (a : p.e≤4) (b : p.f≤3) (c : p.g=0)
    (d : q.e=0) (e : q.f=0) (g : q.g=4) :
    Quart x ∨ Quart y ∨ Quart z := by
  have t := j.total
  obtain ⟨_,_,_,_,r₁,r₂,r₃,_⟩ := j
  unfold Spruce.Rib at r₁ r₂ r₃
  rcases r.fee with h|h
  · exact one_quart r u v (by omega) (by omega) (by omega) (by omega) (by omega) h
  rcases u.fee with k|k
  · have l := one_quart u v r (by omega) (by omega) (by omega) (by omega) (by omega) k
    rcases l with i|i|i
    · exact .inr (.inl i)
    · exact .inr (.inr i)
    · exact .inl i
  have := v.fee
  have l := one_quart v r u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases l with i|i|i
  · exact .inr (.inr i)
  · exact .inl i
  · exact .inr (.inl i)

end Ternary.Albatross
