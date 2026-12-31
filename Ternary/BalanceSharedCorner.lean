import Ternary.BalancePolarQuiet

/-! A shared corner equation with a two-slot remainder. -/
namespace Ternary.BalanceShared
open Cycle Lift
set_option maxHeartbeats 8300000
set_option maxRecDepth 8306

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
structure Corner (W : Atlas d) (g : Tables d) (t : Six) (i j : Fin d) (u v : Six) : Prop where
  left : t≠u
  right : t≠v
  edge : u≠v
  relation : ∀ s, s≠u → s≠v → ∀ x,
    value W g i j x u+value W g i j x v+value W g i j x s=0

theorem basic {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (c : Corner W g t i j u v) (x : Colors d) :
    value W g i j x t+value W g i j x u+value W g i j x v=0 := by
  have := c.relation t c.left c.right x
  omega

theorem same {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (c : Corner W g t i j u v) (s : Six) (m : s≠u) (n : s≠v) (x : Colors d) :
    value W g i j x s=value W g i j x t := by
  have := c.relation s m n x
  have := basic c x
  omega

theorem agree {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (c : Corner W g t i j u v) (d1 : Moves W g t i j l)
    (s : Six) (p : s≠u) (q : s≠v) : W s l=W t l := by
  obtain ⟨x,a,b,n⟩ := d1
  apply Classical.byContradiction
  intro m
  apply n
  apply Rosejay.force (fun z => value W g i j (put x l z) t) (W t l) (W s l) (Ne.symm m)
  · exact fun _ _ z w => same_letter W g _ _ _ _ _ z w
  intro f y b1 b2
  rw [←same c s p q,←same c s p q]
  exact same_letter W g _ _ _ _ _ b1 b2

end Ternary.BalanceShared
