import Ternary.PulsatillaBaseBoundary

/-! The upper weight has an explicit power of two. -/
namespace Ternary.PulsatillaStrict
open Cycle Lift
set_option maxHeartbeats 24080000
set_option maxRecDepth 24086

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaSignal
open PulsatillaTotal
open PulsatillaFold
open PulsatillaScalar
open PulsatillaProduct
open PulsatillaExact
open PulsatillaOdd
open PulsatillaGauge
open PulsatillaSmall
open PulsatillaTwin
open PulsatillaIntro
open PulsatillaMap
open PulsatillaMark
open PulsatillaLift
open PulsatillaFuse
open PulsatillaToken
open PulsatillaChoose
open PulsatillaDirection
open PulsatillaQuery
open PulsatillaCut
open PulsatillaMatch
open PulsatillaBase
theorem high (e : Colors d) (b : Box d) :
    fuel e b=2^width e b*MaskCorner.high e b := by
  classical
  unfold MaskCorner.high
  change fuel e b=2^width e b*(if Upper e b then 1 else 0)
  induction d with
  | zero =>
    have u : Upper e b := fun i => Fin.elim0 i
    simp [fuel,width,u]
  | succ d ih =>
    rw [fuel,width,boundary,ih]
    cases b.1 with
    | one a =>
      by_cases g : a=e 0 <;> simp [pinned,copies,g,Nat.pow_succ,Nat.pow_add,Nat.mul_assoc]
    | omitOne a =>
      by_cases g : a=e 0 <;> simp [pinned,copies,g]

end Ternary.PulsatillaStrict
