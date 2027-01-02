import Ternary.KolkwitziaPaletteDistill

/-! Evaluate a single colour entry exactly. -/
namespace Ternary.KolkwitziaPalette
open Cycle Lift
set_option maxHeartbeats 19310000
set_option maxRecDepth 19316

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount

theorem point_hit (a : β) (f : β → Nat) {T : List β} (h : T.Nodup) :
    total T (fun b => test (a=b)*f b) = test (a∈T)*f a := by
  induction T with
  | nil => rw [total_nil,no (by simp : a ∉ ([] : List β)),Nat.zero_mul]
  | cons b T ih =>
    have u := List.nodup_cons.mp h
    rw [total_cons,ih u.2]
    by_cases e : a=b
    · subst b
      rw [yes rfl,no u.1,yes (List.mem_cons_self ..)]
      simp
    rw [no e,Nat.zero_mul,Nat.zero_add]
    simp only [List.mem_cons,e,false_or]

end Ternary.KolkwitziaPalette
