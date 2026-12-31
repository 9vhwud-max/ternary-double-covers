import Ternary.MaskSlopeScore

/-! Only visible outsiders must avoid a selected singleton. -/
namespace Ternary.MaskSource
open Cycle Lift
set_option maxHeartbeats 8840000
set_option maxRecDepth 8846

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (special sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSpot (prod)
open MaskSlope (frame score project)
def mask (e : Colors d) (b : Box d) := special e (word b)

def trace (e : Colors d) (M y : Bits d) (b : Box d) (z : Bits d) :=
  hit b (input (frame e M y z bot))

def Seen (e : Colors d) (M y : Bits d) (b : Box d) :=
  ∃ z u, hit b (input (frame e M y z u))=1

def Guard (L : List (Box d)) (e : Colors d) (M y : Bits d) :=
  ∀ b∈L, mask e b≠M → Seen e M y b → ∀ i, M i=true → coord b i≠Side.one (e i)

theorem outsider {e : Colors d} {M y : Bits d} {b : Box d}
    (p : Seen e M y b → ∀ i, M i=true → coord b i≠Side.one (e i)) :
    Steady (score e M y b) := by
  by_cases h : Seen e M y b
  · exact MaskAim.steady (MaskSlope.mild (p h) _)
  have z (x u : Bits d) : hit b (input (frame e M y x u))=0 :=
    (Snowjay.binary _ _).resolve_right fun q => h ⟨x,u,q⟩
  have m : score e M y b=(fun _ => 0) := by
    funext x
    simp only [score,z,Marshjay.const,Nat.mul_zero]
  rw [m]
  exact MaskAim.zero

end Ternary.MaskSource
