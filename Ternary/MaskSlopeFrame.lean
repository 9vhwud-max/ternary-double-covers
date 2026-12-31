import Ternary.MaskSpotIntegrate

/-! Forced marks and two alternatives at the remaining positions. -/
namespace Ternary.MaskSlope
open Cycle Lift
set_option maxHeartbeats 8830000
set_option maxRecDepth 8836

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
def project (e : Hue) (m y z u : Bool) : Hue :=
  if m then (if z then e else alt e u) else alt e y

def frame (e : Colors d) (M y z u : Bits d) : Colors d :=
  fun i => project (e i) (M i) (y i) (z i) (u i)

def fee (s : Side) (e : Hue) (m y z : Bool) :=
  s.hit (project e m y z false)+s.hit (project e m y z true)

theorem factor (s : Side) (e : Hue) (m y : Bool) (p : m=true → s≠Side.one e) :
    ∃ c : Nat, c≤2 ∧ fee s e m y true=c*fee s e m y false := by
  suffices fee s e m y true=0 ∨ fee s e m y true=fee s e m y false ∨
      fee s e m y true=2*fee s e m y false by
    rcases this with a|a|a
    · exact ⟨0,by decide,by rw [a,Nat.zero_mul]⟩
    · exact ⟨1,by decide,by rw [a,Nat.one_mul]⟩
    exact ⟨2,by decide,a⟩
  cases s <;> rename_i k <;> revert k e m y <;> decide

end Ternary.MaskSlope
