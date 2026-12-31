import Ternary.TagBlockLink

/-! Four ternary point evaluations give the six-slot conservation law. -/
namespace Ternary.TagExterior
open Cycle Lift
set_option maxHeartbeats 7790000
set_option maxRecDepth 7796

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
open TagBlock (Link)

def value (W : Atlas d) (g : Tables d) (i j : Fin d) (x : Colors d) (t : Six) :=
  bend (g t) i j (observe (W t) x)

def plane (W : Atlas d) (g : Tables d) (i j : Fin d)
    (t : Six) (x : Colors d) (a b : Hue) (u : Six) :=
  Skyjay.contrast (W u) (g u) x i j (W t i) (W t j) a b

theorem conserved {W : Atlas d} {g : Tables d} (h : Exact W g)
    (i j : Fin d) (t : Six) (x : Colors d) (a b : Hue) :
    int6 (plane W g i j t x a b)=0 := by
  have p (s r : Hue) : int6 (fun w => Skyjay.cell (W w) (g w) x i j s r)=((2:Nat) : Int) := by
    have z := congrArg (fun n : Nat => (n : Int)) (h (put (put x j r) i s))
    simpa only [sum6,int6,Skyjay.cell,Int.natCast_add] using z
  have w := p (W t i) (W t j)
  have u := p a (W t j)
  have v := p (W t i) b
  have z := p a b
  simp only [plane,Skyjay.contrast,int6] at *
  omega

theorem direct (W : Atlas d) (g : Tables d) (i j : Fin d) (t : Six)
    (x : Colors d) (a b : Hue) (p : a≠W t i) (q : b≠W t j) :
    plane W g i j t x a b t=value W g i j x t :=
  Skyjay.direct _ _ _ _ _ _ _ _ _ rfl rfl p q

theorem back {W : Atlas d} {g : Tables d} {i j : Fin d} {t u : Six}
    (r : Link W g t i j) (p : u≠t) (x : Colors d) :
    plane W g i j t x (W u i) (W u j) u=value W g i j x u :=
  Skyjay.reverse _ _ _ _ _ _ _ _ _ rfl rfl (r.left u p) (r.right u p)

end Ternary.TagExterior
