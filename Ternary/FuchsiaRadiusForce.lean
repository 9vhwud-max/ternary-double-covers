import Ternary.FuchsiaRadiusBand

/-! Very few contrary singleton letters make a distant pair expensive. -/
namespace Ternary.FuchsiaRadius
open Cycle Lift
set_option maxHeartbeats 17820000
set_option maxRecDepth 17826

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
open FuchsiaBasis
open FuchsiaStep
open FuchsiaRows
open FuchsiaRule
open FuchsiaProduct
open FuchsiaLetters
open FuchsiaSpread
open FuchsiaGain
open FuchsiaRecord
open FuchsiaBlocks
open FuchsiaCost
open FuchsiaMultiply
open FuchsiaCount
open FuchsiaLedger
open FuchsiaLocal
open FuchsiaSelect
open FuchsiaThreshold
open FuchsiaSample
open FuchsiaPortal
open FuchsiaExact
open FuchsiaPhysical
open FuchsiaTransfer
open FuchsiaSymmetry
theorem costRim (r : pairs B≤pairs C) (e : Rim B C) (w : Short B C) :
    Tilted (level n) B C := by
  refine ⟨r,?_⟩
  have := level_rank e.1
  unfold Rim at e
  unfold Short at w
  simp only [show K=1180591620717411303424 by decide,show P=68719476736 by decide,
      show Q=147573952589676412928 by decide] at *
  omega

end Ternary.FuchsiaRadius
