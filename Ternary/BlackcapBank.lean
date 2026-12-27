import Ternary.BlackcapSort

/-! The complete page budget and the certified test. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

/-- Lower values including the shift at the nine positions. The
arguments are the size of the odd set (zero, four or six) and the
sizes of the two classes in nondecreasing order. -/
def bank (g a b : Nat) : Nat :=
  match g,a,b with
  | 0,0,0 => 18000000
  | 0,0,2 => 18000116
  | 0,0,3 => 18080172
  | 0,0,4 => 17601645
  | 0,0,5 => 17163380
  | 0,0,6 => 19066574
  | 0,0,7 => 19603504
  | 0,0,8 => 20001690
  | 0,2,2 => 18000225
  | 0,2,3 => 18753002
  | 0,2,4 => 19274292
  | 0,2,5 => 19603504
  | 0,2,6 => 20001690
  | 0,3,3 => 19644417
  | 0,3,4 => 19603504
  | 0,3,5 => 20130929
  | 0,4,4 => 20001690
  | 4,1,1 => 17893444
  | 4,1,2 => 17869992
  | 4,1,3 => 17790457
  | 4,1,4 => 17573667
  | 4,1,5 => 18187680
  | 4,1,6 => 18617112
  | 4,1,7 => 18853522
  | 4,2,2 => 17098082
  | 4,2,3 => 17573732
  | 4,2,4 => 18177548
  | 4,2,5 => 18617112
  | 4,2,6 => 18853522
  | 4,3,3 => 18308613
  | 4,3,4 => 18617112
  | 4,3,5 => 18853522
  | 4,4,4 => 18853522
  | 6,2,2 => 17713580
  | 6,2,3 => 18038484
  | 6,2,4 => 17821106
  | 6,2,5 => 18143762
  | 6,2,6 => 18358554
  | 6,3,3 => 18000247
  | 6,3,4 => 18143762
  | 6,3,5 => 18445458
  | 6,4,4 => 18358554
  | _,_,_ => 0

def quotePair (q u v : Nat) : Nat :=
  if u+v≤8 then bank q (min u v) (max u v)
  else 298992*(u+v)+9*base-rebate q

theorem quote_swap (q u v : Nat) : quotePair q u v=quotePair q v u := by
  simp only [quotePair,Nat.add_comm u v,Nat.min_comm u v,Nat.max_comm u v]

def auditedPair (u v a b : Nat) : Bool :=
  let A := readPage a
  let B := readPage b
  !ready (combine A B) ||
    Nat.ble (bank (area (shade2 A)) u v) (pageFee (u+v) A B)

def casesAt (u v s : Nat) : Bool :=
  (cards u s).all fun a => !ready (readPage a) ||
    (cards v s).all (auditedPair u v a)

def auditPair (u v : Nat) : Bool := (List.range 16).all (casesAt u v)

theorem audited_pair {u v a b : Nat} (book : auditPair u v=true)
    {s : Nat} (hs : s<16) (ha : a∈cards u s) (hb : b∈cards v s)
    (r : Ordered (readPage a)) (t : Ordered (combine (readPage a) (readPage b))) :
    bank (area (shade2 (readPage a))) u v ≤ pageFee (u+v) (readPage a) (readPage b) := by
  have he := List.all_eq_true.mp book s (List.mem_range.mpr hs)
  have hf := List.all_eq_true.mp he a ha
  simp only [ready_of _ r,Bool.not_true,Bool.false_or] at hf
  have hg := List.all_eq_true.mp hf b hb
  simpa only [auditedPair,ready_of _ t,Bool.not_true,Bool.false_or,Nat.ble_eq] using hg

end Ternary.Blackcap
