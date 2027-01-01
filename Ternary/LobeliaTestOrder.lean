import Ternary.LobeliaTestRenaming

/-! Six additional small cases suffice. -/
namespace Ternary.LobeliaTest
open Cycle Lift
set_option maxHeartbeats 16960000
set_option maxRecDepth 16966

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
open LobeliaCost
open LobeliaSorted
/-- The only length triples reaching the individual test have total at
    most eight, or are one of six sorted triples with positive first
    length and largest length at most six. -/
def Last (a b c : Nat) :=
  a+b+c≤8 ∨ (a+b+c=9 ∧ 0<a ∧ c≤6)

theorem remaining {a b c : Nat} (s : a≤b) (t : b≤c) (e : ¬Large a b c) :
    Last a b c := by
  unfold Large at e
  unfold Last
  omega

theorem fits_last {a b c : Nat} (s : a≤b) (t : b≤c) (e : Last a b c) :
    a≤8 ∧ b≤8 ∧ c≤8 := by
  unfold Last at e
  omega

end Ternary.LobeliaTest
