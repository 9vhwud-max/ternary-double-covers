import Ternary.StiltfinchPage

/-! The price table through six and its finite checker. -/
namespace Ternary.Dovelet
open Lower Chart
set_option maxHeartbeats 6260000
set_option maxRecDepth 6266

open Auk Eider Blackcap Cassowary
open Stiltfinch

/-- The shifted minimum recorded for a pair of sheets. -/
def matrix (g a b : Nat) : Nat :=
  match g,a,b with
  | 0,0,0 => 27000000
  | 0,0,2 => 26560672
  | 0,0,3 => 24632748
  | 0,0,4 => 25466778
  | 0,0,5 => 26055816
  | 0,0,6 => 27356580
  | 0,2,2 => 26692298
  | 0,2,3 => 26812436
  | 0,2,4 => 27409800
  | 0,3,3 => 29166588
  | 4,1,1 => 25448240
  | 4,1,2 => 25013708
  | 4,1,3 => 25621284
  | 4,1,4 => 26649458
  | 4,1,5 => 27043260
  | 4,2,2 => 25978696
  | 4,2,3 => 26813088
  | 4,2,4 => 27356194
  | 4,3,3 => 27043260
  | 6,2,2 => 27000316
  | 6,2,3 => 26999900
  | 6,2,4 => 26760846
  | 6,3,3 => 27000048
  | _,_,_ => 0

def priceFor (q u v : Nat) : Nat :=
  if u+v≤6 then matrix q (min u v) (max u v)
  else 352800*(u+v)+9*fund-371700*q

theorem price_swap (q u v : Nat) : priceFor q u v=priceFor q v u := by
  simp only [priceFor,Nat.add_comm u v,Nat.min_comm u v,Nat.max_comm u v]

def checkCell (u v a b : Nat) : Bool :=
  let A := readPage a
  let B := readPage b
  !ready (combine A B) ||
    Nat.ble (matrix (area (shade2 A)) u v) (pageCost (u+v) A B)

def pairsAt (u v s : Nat) : Bool :=
  (cards u s).all fun a => !ready (readPage a) ||
    (cards v s).all (checkCell u v a)

def auditTwo (u v : Nat) : Bool := (List.range 16).all (pairsAt u v)

theorem inspect_pair {u v a b : Nat} (book : auditTwo u v=true)
    {s : Nat} (hs : s<16) (ha : a∈cards u s) (hb : b∈cards v s)
    (r : Ordered (readPage a)) (t : Ordered (combine (readPage a) (readPage b))) :
    matrix (area (shade2 (readPage a))) u v ≤ pageCost (u+v) (readPage a) (readPage b) := by
  have he := List.all_eq_true.mp book s (List.mem_range.mpr hs)
  have hf := List.all_eq_true.mp he a ha
  simp only [ready_of _ r,Bool.not_true,Bool.false_or] at hf
  have hg := List.all_eq_true.mp hf b hb
  simpa only [checkCell,ready_of _ t,Bool.not_true,Bool.false_or,Nat.ble_eq] using hg

end Ternary.Dovelet
