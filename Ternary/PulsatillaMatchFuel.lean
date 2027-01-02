import Ternary.PulsatillaCutSplit

/-! A multiplicative weight for a reference and an occurrence. -/
namespace Ternary.PulsatillaMatch
open Cycle Lift
set_option maxHeartbeats 24060000
set_option maxRecDepth 24066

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
def copies (v : Fin 3) : Side → Nat
  | .one a => if a=v then 2 else 1
  | .omitOne a => if a=v then 0 else 1

def fuel : {d : Nat} → Colors d → Box d → Nat
  | 0,_,_ => 1
  | _+1,e,b => copies (e 0) b.1 * fuel (cut e) b.2

def pinned (v : Fin 3) : Side → Nat
  | .one a => if a=v then 1 else 0
  | .omitOne _ => 0

def width : {d : Nat} → Colors d → Box d → Nat
  | 0,_,_ => 0
  | _+1,e,b => pinned (e 0) b.1 + width (cut e) b.2

theorem width_le (e : Colors d) (b : Box d) : width e b+pairs b≤d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    have h := ih (cut e) b.2
    rw [width,pairs]
    cases b.1 <;> simp only [pinned] <;> first | omega | split <;> omega

end Ternary.PulsatillaMatch
