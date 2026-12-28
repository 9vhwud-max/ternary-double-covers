import Ternary.SonglarkBook

/-! If every mixed axis has two targets then some real star cuts the deficit down to two. -/
namespace Ternary.Songlark
open Lower Chart
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
variable {g : Fin n → Fin (d+1)}

theorem count_one (g : Fin n → Fin (d+1)) (L : List (Box (d+1))) (i : Fin n) (u : Cut) :
    mass g L [(i,u)]=(takeCut L (g i) u).length := by
  rw [←mass_relabel]
  change mass id L ((g i,u)::relabel (old (g i)) [])=_
  rw [mass_cut,mass_empty]

theorem toll_one (q : Model g L U) (i : Fin n) (u : Cut) :
    2^d+toll g L U [(i,u)] =
      (takeCut L (g i) u).length + (takeCut U (g i) u).length + 2^(n-1) := by
  have y := reserve q (valid_one i u)
  simpa only [weight,count_one,List.length_singleton,Nat.add_sub_cancel] using y

theorem count_two {L : List (Box (d+1+1))} {g : Fin n → Fin (d+1+1)}
    (i j : Fin n) (u v : Cut) {k : Fin (d+1)} (h : old (g i) k=g j) :
    mass g L [(j,v),(i,u)]=(takeCut (takeCut L (g i) u) k v).length := by
  rw [mass_perm _ _ (List.Perm.swap _ _ _),←mass_relabel]
  have e : relabel g [(i,u),(j,v)] = (g i,u)::relabel (old (g i)) [(k,v)] := by
    simp [relabel,h]
  rw [e,mass_cut]
  exact count_one id _ k v

theorem toll_two {L U : List (Box (d+1+1))} {g : Fin n → Fin (d+1+1)}
    (q : Model g L U) (i j : Fin n) (u v : Cut) (b : i≠j)
    {k : Fin (d+1)} (h : old (g i) k=g j) :
    2^d+toll g L U [(j,v),(i,u)] =
      (takeCut (takeCut L (g i) u) k v).length +
      (takeCut (takeCut U (g i) u) k v).length+2^(n-2) := by
  have y := reserve q (valid_more (valid_one i u) (free_one b.symm u) v)
  rw [weight,count_two i j u v h,count_two i j u v h] at y
  exact y

def TwoTargets (g : Fin n → Fin d) (A : List (Box d)) :=
  ∀ i j k, i≠j → i≠k → j≠k → Joint A (g i) (g j) ∨ Joint A (g i) (g k)

theorem release {g : Fin 4 → Fin (d+1)} (q : Model g L U) (z : TwoTargets g L) :
    ∃ i, 2^d≤(singles L (g i)).length+(singles U (g i)).length+2 := by
  apply Classical.byContradiction;intro m
  have c (i : Fin 4) : toll g L U [(i,none)]≤5 := by
    have e := toll_one q i none
    have b : ¬2^d≤(singles L (g i)).length+(singles U (g i)).length+2 := fun r => m ⟨i,r⟩
    simp only [takeCut] at e
    omega
  apply Riflebird.no_board (family g L) (toll g L U)
  refine ⟨board q c,?_⟩
  intro i j k a b e
  rw [arrows,arrows]
  exact z i j k a b e

end Ternary.Songlark
