import Ternary.CurrawongLift

/-! The six-coordinate price certificate, checked with exact natural-number arithmetic. -/
namespace Ternary.Currawong
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird Shoebill
variable {U : List (List (Box (d+2)))} {C : List (Box (d+2))}

def topEdges (l n : Nat) :=
  if n=l+2 then 0 else min (l*l-l) ((n-l)*(n-l)-(n-l))

def credit (r : Nat) := if r=6 then 140 else 0

def lhs (r l n e : Nat) :=
  22*e+153*mixCount 1 (n-1) (6-r) l+4*(2^r*n)+9*mixCount 4 (n-1) (6-r) l

def rhs (r l n : Nat) :=
  credit r+410*(n-1)+44*mixCount 2 (n-1) (6-r) l

theorem table : ∀ r l : Fin 7, ∀ n : Fin 13, l.val≤r.val → l.val+2≤n.val →
    (n.val≤2*l.val ∨ (l.val=0 ∧ n.val=2) ∨ (l.val=1 ∧ n.val=3) ∨
      (l.val=4 ∧ n.val=9)) →
    lhs r.val l.val n.val (topEdges l.val n.val)≤rhs r.val l.val n.val := by
  decide +kernel

theorem limit {n l e : Nat} (h : Fulvetta.Profile n l e) : e≤topEdges l n := by
  have := h.right;have := h.left
  rw [topEdges];split
  next y => rw [h.minimal y];exact Nat.le_refl _
  omega

theorem local_price {n l e r : Nat} (h : Fulvetta.Profile n l e) (c : Fulvetta.Cap l n)
    (x : l≤r) (v : r≤6) : lhs r l n e≤rhs r l n := by
  unfold Fulvetta.Cap at c
  have z : n<13 := by omega
  have a : lhs r l n (topEdges l n)≤rhs r l n :=
    table ⟨r,by omega⟩ ⟨l,by omega⟩ ⟨n,z⟩ x h.length c
  have := limit h
  unfold lhs at *
  omega

end Ternary.Currawong
