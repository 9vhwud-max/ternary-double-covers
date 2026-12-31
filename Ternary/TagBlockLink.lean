import Ternary.TagBlockLedger

/-! An interaction at two uniquely occupied letters is necessary when light choices exist. -/
namespace Ternary.TagBlock
open Cycle Lift
set_option maxHeartbeats 7780000
set_option maxRecDepth 7786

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

structure Link (W : Atlas d) (g : Tables d) (t : Six) (i j : Fin d) : Prop where
  ne : i≠j
  left : ∀ u, u≠t → W u i≠W t i
  right : ∀ u, u≠t → W u j≠W t j
  active : ∃ x, bend (g t) i j x≠0

theorem flat (W : Atlas d) (g : Tables d) (h : Exact W g) (e : Colors d)
    (z : ∀ t, Flat (special e (W t)) (g t)) : 2^d*2+2≤2*bill g := by
  let a : Tables d := fun t x => g t (observe (W t) (sample e x))
  have p : (fun x => sum6 (fun t => a t x))=fun _ => 2 :=
    funext fun x => h (sample e x)
  have r : bill a=2^d*2 := by rw [←area6,p,Marshjay.const]
  rw [←r,bill,bill,←sum_mul]
  conv =>
    lhs
    rhs
    rw [←h e]
  rw [←sum_add]
  exact sum_le _ _ fun t => Juniperjay.one e _ _ (z t)

theorem alone {W : Atlas d} {e : Colors d} (r : Light W e)
    {t : Six} {i : Fin d} (p : special e (W t) i=true) :
    ∀ u, u≠t → W u i≠W t i := by
  have w : W t i=e i := of_decide_eq_true p
  exact fun u m q => m (r i u t (q.trans w) w)

theorem find {W : Atlas d} {g : Tables d} {e : Colors d} (h : Exact W g)
    (r : Light W e) (n : bill g≤2^d) :
    ∃ t i j, Link W g t i j := by
  apply Classical.byContradiction
  intro k
  have p : ∀ t, Flat (special e (W t)) (g t) := by
    intro t i j b x y z
    exact Classical.byContradiction fun f =>
      k ⟨t,i,j,b,alone r x,alone r y,z,f⟩
  have q := flat _ _ h _ p
  omega

end Ternary.TagBlock
