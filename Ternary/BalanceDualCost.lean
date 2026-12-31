import Ternary.BalanceZeroLocked

/-! A nonzero constant corner exceeds the binary budget. -/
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
theorem extra {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (c : Corner W g t i j u v) {y : Colors d} (n : value W g i j y t≠0) :
    0<area (g u)+area (g v) := by
  have a := BalanceShared.basic c y
  by_cases e : value W g i j y u=0
  · have p : value W g i j y v≠0 := by omega
    have q := TagHeavy.priced _ p
    omega
  have q := TagHeavy.priced _ e
  omega

theorem costly {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (c : Corner W g t i j u v) (p : ∀ x, value W g i j x t≠0)
    (s : Six) (m : s≠u) (n : s≠v) : 2^d≤4*area (g s) := by
  apply Sandjay.per_row (i:=i) (j:=j)
  intro x
  have a : value W g i j (paint (W s) x) s ≠ 0 := by rw [same c s m n]; exact p _
  simpa only [value,observe_paint] using a

theorem move {W : Atlas d} {g : Tables d} {i j : Fin d} {t u v : Six}
    (c : Corner W g t i j u v) (n : bill g≤2^d)
    {y : Colors d} (z : value W g i j y t≠0) : ∃ l, Moves W g t i j l := by
  apply Classical.byContradiction
  intro p
  have a (k : Fin d) (w : Colors d) (b e : Hue) :
      value W g i j (put w k b) t=value W g i j (put w k e) t :=
    Classical.byContradiction fun m => p ⟨k,w,b,e,m⟩
  have r (x : Colors d) : value W g i j x t≠0 := by
    rw [everywhere (fun w => value W g i j w t) a x y]
    exact z
  have b := TagHeavy.four_plus g c.edge (2^d) 4 (costly c r)
  have e := extra c z
  omega

end Ternary.BalanceDual
