import Ternary.AsphodelLabelsLocal

/-! Every off-diagonal live pair supplies an alternative. -/
namespace Ternary.AsphodelDial
open Cycle Lift
set_option maxHeartbeats 16800000
set_option maxRecDepth 16806

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
open AsphodelBucket
open AsphodelForks
open AsphodelLabels
theorem to_arrival (g : Upright L) (p : live L v k=1)
    (q : live L v i=1) (ki : k≠i) : 1≤alt k (arrival L i k) v := by
  have pk := from_live g p
  have pi := from_live g q
  obtain ⟨x,hx⟩ := pk.ink
  obtain ⟨a,b,ax,bx,ab⟩ := other_two x
  have transfer (u : Ink) (ne : u≠x) (r : Rise L (child v k u) i k) :
      1≤alt k (arrival L i k) v := by
    have h : Hop k v (child v k u) := ⟨x,u,hx,ne.symm,rfl⟩
    have t := h.pays (arrival L i k)
    rwa [arrival,yes r] at t
  rcases source_step g pk pi ki hx ax bx ab with p|p
  · exact transfer a ax p.1
  exact transfer b bx p.1

end Ternary.AsphodelDial
