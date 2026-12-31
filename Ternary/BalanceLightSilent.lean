import Ternary.BalanceLightPin

/-! No balanced square remains active outside a locked triple. -/
namespace Ternary.BalanceLight
open Cycle Lift
set_option maxHeartbeats 8330000
set_option maxRecDepth 8336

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
theorem quiet {W : Atlas d} {g : Tables d} {i j l p q : Fin d}
    (f : Full W) (h : Exact W g) (n : bill g≤2^d)
    (a : Triple W g i j l) (b : Apart i j l p) (c : Apart i j l q)
    (m : Local W p q) : Silent W g p q := by
  apply Classical.byContradiction
  intro e
  obtain ⟨t,x,y,w,_,_,_,_,r,active⟩ := BalanceDual.from_block h m e
  have z := fun k (v : Moves W g t p q k) => forced f n a b c r v
  obtain ⟨k,u⟩ := BalanceDual.move r n active
  have eq := z k u
  subst k
  have v := locked f r u
  have li : l≠i := fun e => a.mid (e.symm ▸ a.fst)
  have lj : l≠j := fun e => a.mid (e.symm ▸ a.snd)
  have pay (s : Six) (m : s≠x) (o : s≠y) : 2*2^d≤8*area (g s) := by
    apply TagGeometry.split_cost _ b c (pin r z s m o) li lj (floor_one a.lock s)
    obtain ⟨w,wn,we⟩ := v s
    intro k
    rw [we]
    exact wn
  have u1 := TagHeavy.four_plus g r.edge (2*2^d) 8 pay
  have u2 := base a.lock x
  have u3 := base a.lock y
  have u4 : 0<2^d := Nat.pow_pos (by decide)
  omega

end Ternary.BalanceLight
