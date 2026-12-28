import Ternary.FernbirdHigh

/-! Lift a star replacement from a residual path to the original path. -/
namespace Ternary.Goawaybird
open Lower Chart
set_option maxHeartbeats 2890000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill CometInd
variable {x : Window d}
open Trogon Fernbird
def Burst (A M : List (Box d)) (X : Path (Fin d)) :=
  ∃ i, (i,none)∈X ∧ ∀ v, 2^(d-X.length)+1≤
    mass id A (replaceStar X i v)+mass id M (replaceStar X i v)

theorem rename {I J : Type} [DecidableEq I] [DecidableEq J] (f : I → J)
    (a : ∀ i j, f i=f j → i=j) (Y : Path I) (i : I) (v : Fin 3) :
    replaceStar (relabel f Y) (f i) v=relabel f (replaceStar Y i v) := by
  induction Y with
  | nil => rfl
  | cons e Y ih =>
    simp only [replaceStar,relabel,List.map_cons] at *
    split
    · rename_i t;rw [a _ _ t,ite_eq_left rfl,ih]
    next t =>
      rw [ite_eq_right (fun m => t (congrArg f m)),ih]

theorem first (j : Fin (d+1)) (X : Path (Fin d)) (v : Fin 3) :
    replaceStar ((j,none)::relabel (old j) X) j v=(j,some v)::relabel (old j) X := by
  have q : replaceStar (relabel (old j) X) j v=relabel (old j) X := by
    induction X with
    | nil => rfl
    | cons e X ih =>
      simp only [replaceStar,relabel,List.map_cons] at *
      rw [ite_eq_right (old_ne j e.1),ih]
  change (if j=j then (j,some v) else (j,none))::replaceStar _ j v=_
  rw [ite_eq_left rfl,q]

theorem later (j : Fin (d+1)) (u : Cut) (X : Path (Fin d)) (i : Fin d) (v : Fin 3) :
    replaceStar ((j,u)::relabel (old j) X) (old j i) v=
      (j,u)::relabel (old j) (replaceStar X i v) := by
  change (if j=old j i then (old j i,some v) else (j,u))::
    replaceStar (relabel (old j) X) (old j i) v=_
  rw [ite_eq_right (Ne.symm (old_ne j i)),rename _ (old_inj j)]

theorem inherits (m : Burst (takeCut L j u) (takeCut U j u) X) :
    Burst L U ((j,u)::relabel (old j) X) := by
  obtain ⟨i,y,g⟩ := m
  refine ⟨old j i,List.mem_cons_of_mem _ (relabel_mem.mpr ⟨(i,none),y,rfl⟩),?_⟩
  intro v
  rw [later,mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
  exact g v

end Ternary.Goawaybird
