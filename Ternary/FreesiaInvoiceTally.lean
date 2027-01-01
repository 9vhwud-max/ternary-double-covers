import Ternary.FreesiaInvoiceCharge

/-! Sum the payment for each array over all windows. -/
namespace Ternary.FreesiaInvoice
open Cycle Lift
set_option maxHeartbeats 17380000
set_option maxRecDepth 17386

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
open FreesiaSame
open FreesiaChoose
open FreesiaPaid
open FreesiaWitness
theorem expense (L : List (Box d)) (w : Rows 2 A) (sz : A.length=r) :
    Brant.tally (fun c => test (Good L c A)) ≤
    repeatAt A.flatten*mass L + total A.flatten (dirt L A.flatten) +
      4^(2*r)*tailCount L r := by
  have h := census_mono 1 1 (fun c => invoice (L:=L) (c:=c) w sz)
  rw [census_add,census_add,census_mul,uniform_sweep,w.size,sz] at h
  exact Nat.le_trans h (by
    have e := tally_sum A.flatten (fun i y => test (Tainted L A.flatten i y))
    unfold Brant.tally at e
    rw [e]
    exact Nat.le_refl _)

end Ternary.FreesiaInvoice
