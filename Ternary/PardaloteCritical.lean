import Ternary.CreeperRanks

/-! Every violation forces a nonpatchable strongly connected set and a failing abstract price at its size. -/
namespace Ternary.Pardalote
open Lower Chart
set_option maxHeartbeats 3060000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
open Songlark
def Failure (n : Nat) :=
  ∃ p : Crane.Cuts n → Nat, Crane.Quote p ∧ ∀ i, p [(i,none)]+2≤2^(n-1)

theorem bad_price (e : ¬Crane.Standard n) : Failure n := by
  apply Classical.byContradiction
  intro h
  apply e
  intro p u
  apply Classical.byContradiction
  intro b
  refine h ⟨p,u,?_⟩
  intro i
  have : ¬2^(n-1)≤p [(i,none)]+1 := fun z => b ⟨i,z⟩
  omega

theorem size_of_failure (p : 0<n) (e : ¬Crane.Standard n) : 5≤n := by
  by_cases v : n≤4
  · exact (e (Crane.small p v)).elim
  omega

structure Critical (A : List (Box d)) (f : Fin n → Fin d) : Prop where
  count : 5≤n
  bound : n≤d
  inj : ∀ i j, f i=f j → i=j
  active : ∀ i, Core A 3 (f i)
  strong : Strong A f
  failed : Failure n

theorem necessary (p : FlareCut.Balanced A) (h : Fills A M)
    (z : A.length+M.length<2^d+live A) :
    ∃ n, ∃ f : Fin n → Fin d, Critical A f := by
  apply Classical.byContradiction
  intro b
  refine Nat.not_le.mpr z (Creeper.sufficient p h ?_)
  intro n e g a m v
  apply Classical.byContradiction
  intro t
  have r := width ((injective_map g a _).mpr (List.nodup_finRange n))
  exact b ⟨n,g,size_of_failure e t,by simpa using r,a,m,v,bad_price t⟩

end Ternary.Pardalote
