import Ternary.TagSplitCorners

/-! Constant two-slot sums transfer from ternary readings to equal Boolean inputs. -/
namespace Ternary.TagSplit
open Cycle Lift
set_option maxHeartbeats 7980000
set_option maxRecDepth 7986

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
theorem transfer (w t : Colors d) (f g : Bits d → Int) (k : Int)
    (h : ∀ x, f (observe w x)+g (observe t x)=k) (z : Bits d) : f z+g z=k := by
  obtain ⟨x,y,r,p,q,u,v⟩ := corners w t z
  have hx := h x
  have hy := h y
  have hr := h r
  rw [p,u] at hx
  rw [q,v] at hy
  omega

theorem to_bits {W : Atlas d} {g : Tables d} {i j : Fin d} {s t : Six} {k : Int}
    (h : ∀ x, value W g i j x s+value W g i j x t=k) (z : Bits d) :
    bend (g s) i j z+bend (g t) i j z=k :=
  transfer (W s) (W t) _ _ k h z

theorem single {W : Atlas d} {g : Tables d} {i j : Fin d} {s : Six} {k : Int}
    (h : ∀ x, value W g i j x s=k) (z : Bits d) :
    bend (g s) i j z=k := by
  simpa only [value,observe_paint] using h (paint (W s) z)

end Ternary.TagSplit
