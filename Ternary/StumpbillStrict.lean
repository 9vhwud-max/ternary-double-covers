import Ternary.StumpbillPath

/-! A full first colour detects any nontrivial change along a reserve. -/
namespace Ternary.Stumpbill
open Cycle Lift
set_option maxHeartbeats 6410000
set_option maxRecDepth 6416

open Palehead Maskedowl Harlequin
variable {d t h : Nat}

def slope (P : Pack d) (h : Nat) : Prop :=
  ∀ {x y : P.Key}, reaches P x y → ∀ i, i≤h →
    Same i (P.fst x) (P.fst y) → Same i (P.snd x) (P.snd y)

def strict (P : Pack d) (h : Nat) : Prop :=
  ∀ {x y : P.Key}, reaches P x y → Same h (P.fst x) (P.fst y) → x=y

theorem children_equal {P : Pack d} {l r u v : P.Key}
    (s : strict P h) (e : trail P l r u v)
    (a : Same h (P.fst l+P.fst r) (P.fst u+P.fst v)) :
    l=u ∧ r=v := by
  rcases e with ⟨b,rfl⟩|⟨rfl,b⟩
  · exact ⟨s b (strip a (reflex _ _)),rfl⟩
  · exact ⟨rfl,s b (strip_first a (reflex _ _))⟩

theorem below {P : Pack d} {z w : Site t} {l r u v : P.Key}
    (a : Same (h+1) ((node h t P).fst (z,l,r)) ((node h t P).fst (w,u,v))) :
    Same h (P.fst l+P.fst r) (P.fst u+P.fst v) :=
  strip_first (narrow a (Nat.le_succ h)) (blank h (z.2%2) (w.2%2))

theorem root_bit {P : Pack d} {z w : Site t} {l r : P.Key}
    (a : Same (h+1) ((node h t P).fst (z,l,r)) ((node h t P).fst (w,l,r))) :
    z.2%2 = w.2%2 :=
  top_bit (k:=h) (strip a (reflex h.succ (P.fst l+P.fst r)))

theorem strict_node {P : Pack d} (s : strict P h) (t : Nat) :
    strict (node h t P) (h+1) := by
  rintro ⟨z,l,r⟩ ⟨w,u,v⟩ e a
  obtain ⟨m,zr⟩ := route e
  obtain ⟨rfl,rfl⟩ := children_equal s zr (below a)
  have p := root_unique m (Or.inl rfl) (root_bit a)
  rw [p]

end Ternary.Stumpbill
