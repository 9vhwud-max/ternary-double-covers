import Ternary.LobeliaParityGate

/-! Aggregate the page floors on a common parity pattern. -/
namespace Ternary.LobeliaParity
open Cycle Lift
set_option maxHeartbeats 16930000
set_option maxRecDepth 16936

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
variable {A B C : List LetterPair}

def ledger (A B : List LetterPair) := pageCost (A.length+B.length) (sheet A) (sheet B)

theorem three_pages (ab : Shared A B) (bc : Shared B C) (m : Large A.length B.length C.length) :
    27*fund ≤ ledger A B+ledger B C+ledger C A := by
  have ca : Shared C A := Eq.symm (Eq.trans ab bc)
  have u : area (shade2 (sheet B))=area (shade2 (sheet A)) := congrArg area (Eq.symm ab)
  have v : area (shade2 (sheet C))=area (shade2 (sheet A)) := congrArg area ca
  have h := Nat.add_le_add (Nat.add_le_add (floor_for_pair ab) (floor_for_pair bc)) (floor_for_pair ca)
  rw [u,v] at h
  exact Nat.le_trans (price_three rfl u v m) h

end Ternary.LobeliaParity
