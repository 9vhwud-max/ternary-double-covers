import Ternary.AsphodelForksPair

/-! Exchange the three finite indices. -/
namespace Ternary.AsphodelLabels
open Cycle Lift
set_option maxHeartbeats 16790000
set_option maxRecDepth 16796

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
noncomputable def energy (L : List (Box d)) (z : Window d) :=
  sumI (fun k => (width L z k)^2)

theorem rotate (L : List (Box d)) (z : Window d) :
    sumI (fun i => sumI (meetRows L z i))=energy L z := by
  have r (i : Fin d) :
      sumI (meetRows L z i)=sumI (fun k => arrival L i k z * width L z k) := by
    unfold meetRows width
    rw [Brant.across]
    simp only [sumI_mul]
  rw [funext r,Brant.across]
  simp only [energy,width,Nat.pow_two,axis_mul]

theorem fan_sum (L : List (Box d)) (z : Window d) :
    sumI (fans L z)=population L z := Brant.across (fun i k => arrival L i k z)

end Ternary.AsphodelLabels
