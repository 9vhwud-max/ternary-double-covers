import Ternary.BlackcapEight

/-! The positive gap for any three parallel sheets of total mass at least nine. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider

variable {A B C : List LetterPair}

theorem ordered_floor (h : Shared A B) (e : A.length≤B.length) :
    quotePair (area (shade2 (sheet A))) A.length B.length ≤
      pageFee (A.length+B.length) (sheet A) (sheet B) := by
  unfold quotePair
  split
  · next m =>
    rw [Nat.min_eq_left e,Nat.max_eq_right e]
    exact from_audit h m (test_pass e m)
  · next m =>
    have hb := large_page h.frame (by rw [h.mass]; omega) (sheet_shape A) h.empty
      (tie (sheet A) (sheet B))
    rw [h.mass] at hb
    unfold pageFee; omega

theorem page_floor (h : Shared A B) :
    quotePair (area (shade2 (sheet A))) A.length B.length ≤
      pageFee (A.length+B.length) (sheet A) (sheet B) := by
  rcases Nat.le_total A.length B.length with f|f
  · exact ordered_floor h f
  rw [quote_swap,page_flip h,show shade2 (sheet A)=shade2 (sheet B) from h,Nat.add_comm]
  exact ordered_floor (Eq.symm h) f

/-- A uniform gap for all triples with at least nine words.
The bound depends on the common parity size, not on a preferred ordering. -/
def gap (q : Nat) : Nat :=
  if q=0 then 271798 else if q=4 then 856 else 741

abbrev Fits (q n : Nat) := q≤4*n ∧ (n=1 → q=4)

def book (q a b c : Nat) :=
  quotePair q a b+quotePair q b c+quotePair q c a

def testGap (q : Nat) : Prop :=
  ∀ a b c : Fin 10, 9≤a.val+b.val+c.val →
    Fits q a.val → Fits q b.val → Fits q c.val →
      27*base+max (gap q) (76*(a.val+b.val+c.val))≤book q a.val b.val c.val

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 24000000 in
theorem gap_test {q : Nat} (e : q=0 ∨ q=4 ∨ q=6) : testGap q := by
  rcases e with rfl|rfl|rfl <;> unfold testGap Fits <;> decide +kernel

def cap (n : Nat) : Fin 10 := ⟨min 9 n,by omega⟩

theorem cap_pair (q a b : Nat) (hq : q≤6) :
    quotePair q (cap a).val (cap b).val+38*(a+b) ≤
      quotePair q a b+38*((cap a).val+(cap b).val) := by
  have hc := bit_cap q 6
  have hr : rebate q≤2547122 := by unfold rebate; omega
  change quotePair q (min 9 a) (min 9 b)+38*(a+b) ≤ quotePair q a b+38*(min 9 a+min 9 b)
  unfold quotePair
  by_cases e : a+b≤8
  · rw [Nat.min_eq_right (show a≤9 by omega),Nat.min_eq_right (show b≤9 by omega)]
    exact Nat.le_refl _
  · simp only [show ¬min 9 a+min 9 b≤8 by omega,e,ite_false,base]; omega

theorem fit_cap {q : Nat} (l : List LetterPair) (e : area (shade2 (sheet l))=q) :
    Fits q (cap l.length).val := by
  have h := (sheet_shape l).shape
  have := shade_size l
  have := shade_one l
  simp only [Fits,cap]; omega

theorem book_floor {q : Nat} (a : area (shade2 (sheet A))=q) (b : area (shade2 (sheet B))=q)
    (c : area (shade2 (sheet C))=q) (m : 9≤A.length+B.length+C.length) :
    27*base+max (gap q) (76*(A.length+B.length+C.length)) ≤ book q A.length B.length C.length := by
  have ht := gap_test (q:=q) (by rw [←a]; exact (sheet_shape A).shape)
    (cap A.length) (cap B.length) (cap C.length) (by simp only [cap]; omega)
    (fit_cap _ a) (fit_cap _ b) (fit_cap _ c)
  have hq : q≤6 := by have := (sheet_shape A).shape; omega
  have r := cap_pair q A.length B.length hq
  have s := cap_pair q B.length C.length hq
  have t := cap_pair q C.length A.length hq
  have hcap (n : Nat) : (cap n).val≤n := Nat.min_le_right _ _
  have := hcap A.length
  have := hcap B.length
  have := hcap C.length
  unfold book at ht ⊢; omega

def bill (A B : List LetterPair) := pageFee (A.length+B.length) (sheet A) (sheet B)

theorem high (ab : Shared A B) (bc : Shared B C) (m : 9≤A.length+B.length+C.length) :
    27*base+max (gap (area (shade2 (sheet A)))) (76*(A.length+B.length+C.length)) ≤
      bill A B+bill B C+bill C A := by
  have ca : Shared C A := Eq.symm (Eq.trans ab bc)
  have u : area (shade2 (sheet B))=area (shade2 (sheet A)) := congrArg area (Eq.symm ab)
  have v : area (shade2 (sheet C))=area (shade2 (sheet A)) := congrArg area ca
  have h := Nat.add_le_add (Nat.add_le_add (page_floor ab) (page_floor bc)) (page_floor ca)
  rw [u,v] at h
  exact Nat.le_trans (book_floor rfl u v m) h

end Ternary.Blackcap
