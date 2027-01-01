import Ternary.LobeliaFloorsGrid

/-! Clip the three lengths while preserving the high case. -/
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
theorem clip_region {a b c : Nat} (e : Large a b c) :
    Large (cap a).val (cap b).val (cap c).val := by
  simp only [Large,cap] at *
  omega

variable {A B C : List LetterPair}

theorem price_three {q : Nat} (a : area (shade2 (sheet A))=q)
    (b : area (shade2 (sheet B))=q) (c : area (shade2 (sheet C))=q)
    (m : Large A.length B.length C.length) :
    27*fund ≤ threeCost q A.length B.length C.length := by
  have ht := clipped (q:=q) (by rw [←a]; exact (sheet_shape A).shape)
    (cap A.length) (cap B.length) (cap C.length) (clip_region m)
    (fit_cap _ a) (fit_cap _ b) (fit_cap _ c)
  exact Nat.le_trans ht (Nat.add_le_add
    (Nat.add_le_add (cap_price q _ _) (cap_price q _ _)) (cap_price q _ _))

end Ternary.LobeliaParity
