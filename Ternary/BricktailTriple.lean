import Ternary.BricktailAffine

/-! The three simultaneous page charges pay the entire bill from size nine. -/
namespace Ternary.Bricktail
open Lower Chart
set_option maxHeartbeats 6270000
set_option maxRecDepth 6276

open Auk Eider Blackcap Cassowary
open Stiltfinch
open Dovelet

def threeCost (q a b c : Nat) :=
  priceFor q a b+priceFor q b c+priceFor q c a

def nine (q : Nat) : Prop :=
  ∀ a b c : Fin 10, 9≤a.val+b.val+c.val →
    Fits q a.val → Fits q b.val → Fits q c.val →
      27*fund≤threeCost q a.val b.val c.val

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 24000000 in
theorem end_test {q : Nat} (e : q=0 ∨ q=4 ∨ q=6) : nine q := by
  rcases e with rfl|rfl|rfl <;> unfold nine Fits <;> decide +kernel

theorem cap_price (q a b : Nat) :
    priceFor q (cap a).val (cap b).val ≤ priceFor q a b := by
  change priceFor q (min 9 a) (min 9 b) ≤ priceFor q a b
  unfold priceFor
  by_cases e : a+b≤6
  · rw [Nat.min_eq_right (show a≤9 by omega),Nat.min_eq_right (show b≤9 by omega)]
    exact Nat.le_refl _
  · simp only [show ¬min 9 a+min 9 b≤6 by omega,e,ite_false]; omega

variable {A B C : List LetterPair}

theorem price_three {q : Nat} (a : area (shade2 (sheet A))=q)
    (b : area (shade2 (sheet B))=q) (c : area (shade2 (sheet C))=q)
    (m : 9≤A.length+B.length+C.length) :
    27*fund ≤ threeCost q A.length B.length C.length := by
  have ht := end_test (q:=q) (by rw [←a]; exact (sheet_shape A).shape)
    (cap A.length) (cap B.length) (cap C.length) (by simp only [cap]; omega)
    (fit_cap _ a) (fit_cap _ b) (fit_cap _ c)
  exact Nat.le_trans ht (Nat.add_le_add
    (Nat.add_le_add (cap_price q _ _) (cap_price q _ _)) (cap_price q _ _))

def ledger (A B : List LetterPair) := pageCost (A.length+B.length) (sheet A) (sheet B)

theorem three_pages (ab : Shared A B) (bc : Shared B C) (m : 9≤A.length+B.length+C.length) :
    27*fund ≤ ledger A B+ledger B C+ledger C A := by
  have ca : Shared C A := Eq.symm (Eq.trans ab bc)
  have u : area (shade2 (sheet B))=area (shade2 (sheet A)) := congrArg area (Eq.symm ab)
  have v : area (shade2 (sheet C))=area (shade2 (sheet A)) := congrArg area ca
  have h := Nat.add_le_add (Nat.add_le_add (floor_for_pair ab) (floor_for_pair bc)) (floor_for_pair ca)
  rw [u,v] at h
  exact Nat.le_trans (price_three rfl u v m) h

end Ternary.Bricktail
