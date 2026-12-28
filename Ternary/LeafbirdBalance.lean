import Ternary.LeafbirdLayer

/-! Keep just the transverse totals in each layer payment. -/
namespace Ternary.Leafbird
open Lower Chart
set_option maxHeartbeats 2940000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
def cash (x : Strip) := 300*(2*half x+x none)
def debit (o : Nat) (x : Strip) := tax o (useCount x)
def stub (o k : Nat) (p : Plate) := fee k (rate p) o
def layerCash (q : Layer) := cash (lineX q)+cash (lineY q)+cash (lineZ q)
def levy (q : Layer) (u v : Nat) :=
  debit u (lineX q)+debit u (lineY q)+debit v (lineZ q)
def value (q : Layer) (a b c o p : Nat) :=
  layerCash q+stub o a (sheetA q)+stub o b (sheetB q)+stub p c (sheetC q)

/-- The vote functions no longer occur in the numerical conclusions. -/
structure Balance (q : Layer) (a b c : Nat) : Prop where
  plain : 14001+300*(q none none none%2)+levy q 2 2≤value q a b c 3 3
  regular : 14401+levy q 0 1≤value q a b c 0 1
  special : 2≤q none none none → 14401+levy q 1 1≤value q a b c 2 2

theorem balance {q : Layer} {a b c : Nat} {u v w x y z : Votes}
    (r : Proper q) (m : Link q a b c u v w x y z) :
    Balance q a b c := by
  have t := layer r m
  constructor
  · simp only [levy,←Nat.add_assoc]
    exact t.plain
  · simp only [levy,←Nat.add_assoc]
    exact t.regular
  intro h
  simp only [levy,←Nat.add_assoc]
  exact t.special h

end Ternary.Leafbird
