import Ternary.PulsatillaIntroBound

/-! The first counter records both parities. -/
namespace Ternary.PulsatillaMap
open Cycle Lift
set_option maxHeartbeats 23970000
set_option maxRecDepth 23976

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
theorem parity (e : Colors d) (u : Bits d) (b : Box d) :
    scan false e u b%2=(votes e u b).1 ∧ scan true e u b%2=(votes e u b).1 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨a,c⟩ := ih (cut e) (cut u) b.2
    have h := even (entries (e 0) (u 0) b.1) _ _ (a.trans c.symm)
    rw [a] at h
    exact h

end Ternary.PulsatillaMap
