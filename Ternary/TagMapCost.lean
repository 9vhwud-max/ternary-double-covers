import Ternary.TagHeavyExtra

/-! A constant active square charges four slots in every fibre. -/
namespace Ternary.TagMap
open Cycle Lift
set_option maxHeartbeats 7860000
set_option maxRecDepth 7866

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
open TagExterior (Square value plane)
open TagGap (DoubleCell)
open TagSymmetry (opposite paired Solo Exclusive)
open TagRelation (Moves Shape)
open TagChoice (third read3 signs determined)
open TagRank (Locked)
open TagHeavy (active_point four_plus extra)
theorem nowhere {W : Atlas d} {g : Tables d} {i j : Fin d} {t : Six}
    (r : Link W g t i j) (p : ∀ l, ¬Moves W g t i j l) :
    ∀ x, value W g i j x t≠0 := by
  obtain ⟨y,n⟩ := active_point r
  intro x
  have a (k : Fin d) (z : Colors d) (b c : Hue) :
      value W g i j (put z k b) t=value W g i j (put z k c) t :=
    Classical.byContradiction fun m => p k ⟨z,b,c,m⟩
  rw [everywhere (fun z => value W g i j z t) a x y]
  exact n

theorem solo_cost {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (h : Exact W g) (r : Link W g t i j) (c : DoubleCell W t i j u v)
    (p : ∀ x, value W g i j x t≠0) (s : Six) (m : s≠u) (n : s≠v) :
    2^d≤4*area (g s) := by
  apply Sandjay.per_row (i:=i) (j:=j)
  intro x
  have a : value W g i j (paint (W s) x) s ≠ 0 := by
    by_cases b : s=t
    · rw [b]; exact p _
    have e := opposite h r c b m n (paint (W s) x)
    have f := p (paint (W s) x)
    omega
  simpa only [value,observe_paint] using a

end Ternary.TagMap
