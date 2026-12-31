import Ternary.PriceMapPlane

/-! The two pure lines force purity on two further parallel lines. -/
namespace Ternary.PriceMap
open Cycle Lift
set_option maxHeartbeats 8660000
set_option maxRecDepth 8666

open Rustywing (Hue)
open Marshjay (Colors Bits)
open Larkjay
open Rainjay (observe see_edit)
open Bronzejay (Six Atlas)
open TagProjection
open PriceTerm (live Drop)
open PriceEnd (Clean)
variable {d : Nat}
theorem actual {W : Atlas d} {g : Tables d} {i j : Fin d} {s t : Six} {x : Colors d}
    (h : Exact W g) (n : i≠j) (m : s≠t)
    (r : Drop W g x s i) (z : Drop W g x t j)
    (a : x i≠W s i) (b : x j≠W t j) :
    Cross (grid W g i j x) (fun k => W k i) (fun k => W k j) (x i) (x j) s t := by
  have y := PriceEnd.owner h r a
  have w := PriceEnd.owner h z b
  have p : x j≠W s j := Ne.symm ((PriceEnd.here h z).off s (by omega))
  have q : x i≠W t i := Ne.symm ((PriceEnd.here h r).off t (by omega))
  refine ⟨m,fun _ _ => h _,?_,?_,r.1,z.1,?_,?_,?_,?_⟩
  · simp only [grid,same,y,Nat.zero_lt_one]
  · simp only [grid,same,w,Nat.zero_lt_one]
  · intro l k e
    apply PriceEnd.clean h (s:=s)
    rcases e with g1|g1
    · rw [g1,same];exact r
    rw [g1]
    exact PriceEnd.stable r p (Ne.symm (z.1 s m))
  · intro l k e
    unfold grid
    rw [swap _ (Ne.symm n)]
    apply PriceEnd.clean h (s:=t)
    rcases e with g1|g1
    · rw [g1,same];exact z
    rw [g1]
    exact PriceEnd.stable z q (Ne.symm (r.1 t (Ne.symm m)))
  · exact fun _ _ _ _ => unchanged W g _ _ _
  intro k l u v e f
  unfold grid
  rw [swap _ (Ne.symm n),swap _ (Ne.symm n)]
  exact unchanged W g _ _ _ e f

end Ternary.PriceMap
