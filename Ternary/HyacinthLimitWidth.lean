import Ternary.HyacinthRatioCeiling

/-! A one-unit rounding allowance for the smaller coefficient. -/
namespace Ternary.HyacinthLimit
open Cycle Lift
set_option maxHeartbeats 18530000
set_option maxRecDepth 18536

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
open HyacinthIncident
open HyacinthReceipt
open HyacinthSampling
open GentianChannels (span)
open GentianZone (within)
open GentianVariance (singles)
open HyacinthSelective
open HyacinthCharter
open HyacinthPrice
open HyacinthSieve
open GentianMarks (Trigger)
open FuchsiaSpread
open FuchsiaBasis (K)
variable {h : Nat}
open HyacinthUnion
open HyacinthSuppress
open FuchsiaRadius (Rim level)
open FuchsiaEscape (Simultaneous Strong)
open GentianTailwind (Separation)
open HyacinthLocal
open HyacinthSeparation
open HyacinthGeometry
open HyacinthRatio
def width (h : Nat) := 841*K*h

theorem fits (p : 0<h) (d : width h ^ 2≤n) (u : width h*t≤n)
    (r : width h*R≤n+width h) : h*tariff t R≤n := by
  have i : 841≤width h := Nat.le_trans (by decide : 841≤841*K)
    (Nat.le_mul_of_pos_right _ p)
  have k := Nat.le_trans (Nat.mul_le_mul_right (width h) i)
    (show width h*width h≤n by simpa [Nat.pow_two] using d)
  unfold width at k u r
  unfold tariff
  have w : 841*(h*(K*(560*t+280*R+12)))=
      560*(841*K*h*t)+280*(841*K*h*R)+12*(841*K*h) := by grind
  exact arithmetic u r k w
where
  arithmetic {x y z w N : Nat} (a : x≤N) (b : y≤N+z)
      (c : 841*z≤N) (e : 841*w=560*x+280*y+12*z) : w≤N := by omega

end Ternary.HyacinthLimit
