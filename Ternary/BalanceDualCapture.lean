import Ternary.BalanceDualCost

/-! A nonsilent balanced pair produces a locked triple. -/
namespace Ternary.BalanceDual
open Cycle Lift
set_option maxHeartbeats 8320000
set_option maxRecDepth 8326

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
open BalanceZero (exclusive locked)
theorem from_block {W : Atlas d} {g : Tables d} {i j : Fin d}
    (h : Exact W g) (m : Local W i j) (p : ¬Silent W g i j) :
    ∃ t u v x a b, Block (occ W i j) a b ∧ Synchronized W i j a b u v ∧
      Corner W g t i j u v ∧ value W g i j x t≠0 := by
  apply Classical.byContradiction
  intro r
  apply p
  intro a b u v e w x
  obtain ⟨t,q,s,_⟩ := TagGap.spare u v u v u
  have f := BalancePolar.equation h m e w
  apply Classical.byContradiction
  intro z
  apply r
  refine ⟨t,u,v,x,a,b,e,w,⟨q,s,w.ne,f⟩,?_⟩
  have := f t q s x
  unfold TagObstruction.joint at z
  omega

theorem capture {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (f : Full W) (e : i≠j) (m : Local W i j) (c : Corner W g t i j u v)
    (p : Moves W g t i j l) : Triple W g i j l :=
  ⟨e,exclusive m.1,exclusive m.2,TagRelation.not_end (shape f c p),locked f c p⟩

end Ternary.BalanceDual
