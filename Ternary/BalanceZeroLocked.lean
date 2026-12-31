import Ternary.BalanceZeroCommon

/-! One nonzero constant on the whole Boolean cube for every slot. -/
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
theorem uniform {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (f : Full W) (c : Corner W g t i j u v) (p : Moves W g t i j l) :
    ∃ z, z≠0 ∧ ∀ s x, third (g s) i j l x=z := by
  obtain ⟨y,n⟩ := TagRank.witness p
  have m := shape f c p
  refine ⟨read3 W g i j l t y,n,?_⟩
  intro s x
  have a := signs c m s (paint (W s) x)
  rw [fixed f c m _ y] at a
  simpa only [read3,observe_paint] using a

theorem locked {W : Atlas d} {g : Tables d} {i j l : Fin d} {t u v : Six}
    (f : Full W) (c : Corner W g t i j u v) (p : Moves W g t i j l) :
    Locked g i j l := by
  obtain ⟨z,n,q⟩ := uniform f c p
  exact fun s => ⟨z,n,q s⟩

theorem exclusive {W : Atlas d} {i : Fin d} (b : Twice (fun t => W t i)) :
    Exclusive W i := by
  intro t u a _
  obtain ⟨v,w,n,e,h⟩ := b (W t i)
  by_cases v1 : v=t
  · exact (a w (fun q => n (v1.trans q.symm)) h).elim
  exact (a v v1 e).elim

end Ternary.BalanceZero
