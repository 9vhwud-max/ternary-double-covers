import Ternary.LobeliaPairedSlots

/-! The parity-refined floor on pairs of small sheets. -/
namespace Ternary.LobeliaPaired
open Cycle Lift
set_option maxHeartbeats 16900000
set_option maxRecDepth 16906

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
/-- The shifted minimum recorded for a pair of sheets. -/
def matrix (g a b : Nat) : Nat :=
  match g,a,b with
  | 0,0,0 => 22500000
  | 0,0,2 => 22128234
  | 0,0,3 => 21252816
  | 0,0,4 => 21422196
  | 0,0,5 => 21701564
  | 0,0,6 => 22904928
  | 0,2,2 => 22643252
  | 0,2,3 => 22800709
  | 0,2,4 => 23431088
  | 0,3,3 => 23913576
  | 4,1,1 => 22031938
  | 4,1,2 => 20335368
  | 4,1,3 => 21356848
  | 4,1,4 => 21712845
  | 4,1,5 => 22500060
  | 4,2,2 => 20685160
  | 4,2,3 => 21712845
  | 4,2,4 => 22718560
  | 4,3,3 => 22500060
  | 6,2,2 => 21672644
  | 6,2,3 => 21924280
  | 6,2,4 => 22306676
  | 6,3,3 => 22418388
  | _,_,_ => 0

def priceFor (q u v : Nat) : Nat :=
  if u+v≤6 then matrix q (min u v) (max u v)
  else 255968*(u+v)+9*fund-271966*q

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

end Ternary.LobeliaPaired
