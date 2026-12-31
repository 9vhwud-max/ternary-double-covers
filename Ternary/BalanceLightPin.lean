import Ternary.BalanceDualCapture

/-! The moving coordinate of an external square is forced. -/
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
theorem forced {W : Atlas d} {g : Tables d} {i j l p q z : Fin d} {t u v : Six}
    (f : Full W) (n : bill g≤2^d)
    (a : Triple W g i j l) (b : Apart i j l p) (c : Apart i j l q)
    (r : Corner W g t p q u v) (m : Moves W g t p q z) : z=l := by
  have k := TagRelation.not_end (shape f r m)
  have zi : z≠i := by intro e; subst z; exact k a.fst
  have zj : z≠j := by intro e; subst z; exact k a.snd
  apply Classical.byContradiction
  intro e
  have u := TagCritical.collide a.lock (locked f r m) b c ⟨zi,zj,e⟩
  have v : 0<2^d := Nat.pow_pos (by decide)
  omega

theorem pin {W : Atlas d} {g : Tables d} {p q l : Fin d} {t u v : Six}
    (r : Corner W g t p q u v)
    (z : ∀ k, Moves W g t p q k → k=l) (s : Six) (m : s≠u) (n : s≠v) :
    Pinned (g s) p q l := by
  intro x y e
  let a := paint (W s) x
  let b := paint (W s) y
  have k : a l=b l := by simp only [a,b,paint,e]
  have j := TagFamily.same_read z a b k
  have f : value W g p q a s=value W g p q b s := by
    rw [same r s m n,same r s m n];exact j
  simpa only [value,a,b,observe_paint] using f

end Ternary.BalanceLight
