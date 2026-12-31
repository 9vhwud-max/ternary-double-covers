import Ternary.MaskGridDetach

/-! One companion works simultaneously in every direction. -/
namespace Ternary.MaskGrid
open Cycle Lift
set_option maxHeartbeats 9050000
set_option maxRecDepth 9056

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
open MaskFlow (base apex only)
open MaskQuery (spans stays crosses)
open MaskProbe (debt fee invoice burden)
theorem other {L : List (Box d)} (h : Double L) {e : Colors d} {y : Bits d}
    {b : Box d} (m : b∈L) (u : base e y b=1) :
    ∃ c∈L, base e y c=1 ∧ ∀ f : Box d → Nat, (∀ a, f a≤base e y a) →
      gather L f=f b+f c := by
  obtain ⟨R,r,v⟩ := detach m
  have p : gather L (base e y)=2 := h _
  rw [v,u] at p
  obtain ⟨c,k,a⟩ := pick (show 0<gather R (base e y) by omega)
  obtain ⟨S,_,w⟩ := detach k
  rw [w] at p
  refine ⟨c,r _ k,by omega,?_⟩
  intro f t
  have s := MaskWeight.increase S f (base e y) fun z _ => t z
  rw [v,w]
  omega

theorem lower (e : Colors d) (y : Bits d) (i : Fin d) (a : Box d) :
    crosses e y i a≤base e y a := by
  have s : apex e y i a=0 ∨ apex e y i a=1 := MaskShare.bit _ _
  unfold crosses
  rcases s with p|p <;> simp [p]

end Ternary.MaskGrid
