import Ternary.LeafbirdBudget

/-! Link a full letter layer and its votes to the three simultaneous ticket inequalities. -/
namespace Ternary.Leafbird
open Lower Chart
set_option maxHeartbeats 2940000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
abbrev Layer := Cut → Cut → Cut → Nat
def sheetA (q : Layer) : Plate := q none
def sheetB (q : Layer) : Plate := fun x => q x none
def sheetC (q : Layer) : Plate := fun x y => q x y none

def lineX (q : Layer) : Strip := fun x => q x none none
def lineY (q : Layer) : Strip := fun y => q none y none
def lineZ (q : Layer) : Strip := q none none

def Rises (q : Layer) := q none none none=0 →
  (∀ i, 2≤lineX q (some i)) ∨ (∀ i, 2≤lineY q (some i)) ∨ (∀ i, 2≤lineZ q (some i))

structure Covered (p : Plate) (a b : Votes) (k : Nat) : Prop where
  row : ∀ i j, a i≤high (interior p i j)
  col : ∀ i j, b j≤high (interior p i j)
  transverse : k≤hot (interior p)

structure Link (q : Layer) (a b c : Nat) (u v w x y z : Votes) : Prop where
  X : Alloc (lineX q) u v
  Y : Alloc (lineY q) w x
  Z : Alloc (lineZ q) y z
  A : Covered (sheetA q) w z a
  B : Covered (sheetB q) v y b
  C : Covered (sheetC q) u x c

structure Proper (q : Layer) : Prop where
  a : Rules (sheetA q)
  b : Rules (sheetB q)
  c : Rules (sheetC q)
  rise : Rises q

theorem turn_covered {p : Plate} {a b : Votes} {k : Nat}
    (r : Covered p a b k) : Covered (turn p) b a k := by
  refine ⟨fun i j => r.col j i,fun i j => r.row j i,?_⟩
  have e : hot (interior (turn p))=hot (interior p) :=
    sq_flip (fun i j => high (interior p i j))
  rw [e];exact r.transverse

theorem layer {q : Layer} {a b c : Nat} {u v w x y z : Votes}
    (r : Proper q) (m : Link q a b c u v w x y z) :
    Receipt (q none none none)
      (record (lineX q) u v) (record (lineY q) w x) (record (lineZ q) y z)
      (fee a (rate (sheetA q))) (fee b (rate (sheetB q))) (fee c (rate (sheetC q))) := by
  have R := turn_covered m.B
  have p := grant (flip r.b) y z u v R.row R.col R.transverse
  rw [rate_turn] at p
  refine receipt (noted m.X (r.c.vertical none)) (noted m.Y (r.c.horizontal none))
    (noted m.Z (r.a.horizontal none)) ?_
    (grant r.a w x y z m.A.row m.A.col m.A.transverse) p
    (grant r.c u v w x m.C.row m.C.col m.C.transverse)
  intro h
  rcases r.rise h with t|t|t
  · exact .inl (boosted _ _ _ t)
  · exact .inr (.inl (boosted _ _ _ t))
  exact .inr (.inr (boosted _ _ _ t))

end Ternary.Leafbird
