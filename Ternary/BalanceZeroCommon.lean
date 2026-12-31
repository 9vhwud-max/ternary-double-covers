import Ternary.BalanceSharedSplit

/-! A common sign on all third differences of a moving square. -/
namespace Ternary.BalanceZero
open Cycle Lift
set_option maxHeartbeats 8310000
set_option maxRecDepth 8316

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
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
open TagMass (total)
open TagFlat (Synchronized)
open TagRelation (Moves Shape same_letter)
open TagChoice (third read3 compare)
open TagRank (Locked)
open TagSymmetry (Exclusive)
open TagMap (Triple)
open TagInduction (cube base floor_one)
open TagCritical (Apart)
open TagFamily (Pinned)
open BalanceExterior (Local)
open BalancePolar (Silent)
open BalanceShared (Corner same shape duo)
theorem signs {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (c : Corner W g t i j u v) (m : Shape W t u v l) (s : Six) (x : Colors d) :
    read3 W g i j l s x=read3 W g i j l t x := by
  by_cases a : s=u
  · subst s; exact (duo c m x).1
  by_cases b : s=v
  · subst s; exact (duo c m x).2
  let k := alt (W t l) false
  have y : k≠W t l := away _ _
  have e := m.common s a b
  have z : k≠W s l := by rw [e];exact y
  rw [TagChoice.compare W g i j l s x z,TagChoice.compare W g i j l t x y,
    e,same c s a b,same c s a b]

theorem fixed {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (f : Full W) (c : Corner W g t i j u v)
    (m : Shape W t u v l) (x y : Colors d) :
    read3 W g i j l t x=read3 W g i j l t y := by
  apply everywhere (read3 W g i j l t) _ x y
  intro k z a b
  obtain ⟨s,e⟩ := f k (alt (W t k) false)
  have n : W t k≠W s k := by rw [e]; exact Ne.symm (away _ _)
  apply Rosejay.force (fun p => read3 W g i j l t (put z k p)) (W t k) (W s k) n
  · intro p q p1 q1
    simp only [read3,see_edit,p1,q1,decide_false]
  intro p q p1 q1
  rw [←signs c m s,←signs c m s]
  simp only [read3,see_edit,p1,q1,decide_false]

end Ternary.BalanceZero
