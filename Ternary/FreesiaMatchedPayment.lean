import Ternary.FreesiaAttachRestore

/-! A pair of leading positions that completes this array. -/
namespace Ternary.FreesiaMatched
open Cycle Lift
set_option maxHeartbeats 17250000
set_option maxRecDepth 17256

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
open FreesiaVector
open FreesiaRecord
open FreesiaTwins
open FreesiaAttach
noncomputable def price (P : List α → Prop) (f : InkAt α β)
    (A : List (List α)) (a b : α) :=
  test (Aligned P f ([a,b]::A))

theorem pay {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    {A : List (List α)} (v : Coloured C f) (hx : Fixed x P R f)
    (many : C.length^A.flatten.length<x.length) :
    test (Aligned R (bundle f x) A) ≤ forward (price P f A) x := by
  by_cases h : Aligned R (bundle f x) A
  · rw [yes h]
    apply buy_pair _ (signature f A) x (sample A.flatten.length C)
      (fun a _ => signature_in v A a)
    · rw [sample_card]; exact many
    intro a ha b hb same
    rw [price,yes (restore hx h ha hb same)]
    decide
  rw [no h]
  exact Nat.zero_le _

end Ternary.FreesiaMatched
