import Ternary.PulsatillaSmallEntries

/-! Both orientations preserve the same parities. -/
namespace Ternary.PulsatillaTwin
open Cycle Lift
set_option maxHeartbeats 23950000
set_option maxRecDepth 23956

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
theorem even {a b c t : Nat} (h : Mode a b c t) (x y : Nat) (p : x%2=y%2) :
    (a*x)%2=c*(x%2) ∧ (b*y)%2=c*(x%2) := by
  rcases h with ⟨rfl,_,rfl|rfl,rfl|rfl⟩ | ⟨rfl,_,rfl|rfl,rfl|rfl⟩ |
    ⟨rfl,_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;> omega

end Ternary.PulsatillaTwin
