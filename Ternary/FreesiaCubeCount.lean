import Ternary.FreesiaPowerBase

/-! Supersaturation of aligned binary cubes in any finite relation. -/
namespace Ternary.FreesiaCube
open Cycle Lift
set_option maxHeartbeats 17320000
set_option maxRecDepth 17326

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaScale FreesiaDraw FreesiaPaint FreesiaTable FreesiaVector FreesiaMatched FreesiaCount
open FreesiaRank
open FreesiaTail
open FreesiaMix
open FreesiaQuotient
open FreesiaPower
/-- Palette-sensitive supersaturation; all entries are sampled with replacement. -/
theorem supersaturate (X : List α) (P : List α → Prop) (f : InkAt α β)
    (C : List β) (k : Nat) (hX : 0<X.length) (v : Coloured C f) :
    X.length^(2*k) * amount X k P ^ rank k C.length ≤
    (X.length^k)^rank k C.length * (factor k C.length * cubes X k P f) :=
  every_row X hX k β P C f v

theorem two (c : Nat) : rank 2 c=(c^2+1)*2 := by
  rw [rank,(row_one _).1]
  rfl

end Ternary.FreesiaCube
