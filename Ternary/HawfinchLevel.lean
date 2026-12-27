import Ternary.HawfinchSpare

/-! A single obstruction simultaneously enforced at every mixed axis. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

theorem basic_level (ih : Leveling d) (p : FlareCut.Balanced L)
    (s : ¬Obstruction L (Solo L)) {e : Nat} (he : e≤1) (h : CheckAt L U e) :
    Enough L U e := by
  have v (i u) := ih.basic _ _ (LimeProfile.fixed p i u)
    (mixed_child (child_fixed L i u) s) e he (fixed_check h i u)
  apply Classical.byContradiction
  intro hn
  have full (i) : Tri L i := by
    apply Classical.byContradiction
    intro no
    have y := ih.basic _ _ (LimeFree.evenSingles p i)
      (mixed_child (child_free L i) s) 0 (by decide) (fresh p (each h i) no)
    apply hn
    apply settle i (v i) y
    have := reach_base L i
    omega
  have l : live L≤1 := by unfold live;split <;> decide
  have many : ¬Small L := fun b =>
    hn ((stages (d+1)).plain _ _ p (rank_small b) e he h)
  have costs (i) (m : Solo L i) (a) : 3≤pop L i a := by
    apply Nat.le_of_not_gt
    intro t
    have hz := price (i:=i) ih p s (by decide : 0≤1) (fun x _ => each h i x) a
    apply hn
    apply settle i (v i) hz
    have := reach_all (full i) m
    omega
  apply s
  apply original _ (fun _ t => t)
  refine ⟨p,many,full,costs,?_⟩
  intro i m
  by_cases b : Broad L i
  · exact Or.inl b
  right
  apply Classical.byContradiction
  intro r
  have g : SomeStar L U i := fun x _ => each h i x
  apply hn
  apply settle i (v i) (cut_relay ih p s g b r)
  have := reach_all (full i) m
  omega

theorem levels (d : Nat) : Leveling d := by
  induction d with
  | zero => exact zero_level
  | succ d ih =>
    exact ⟨fun _ _ p s _ he h => basic_level ih p s he h,
      fun _ _ p s _ t h => spare_step ih p s t h⟩

theorem without_knot (p : FlareCut.Balanced A) (s : ¬Obstruction A (Solo A))
    (h : Fills A M) : Enough A M 0 :=
  (levels d).basic _ _ p s 0 (by decide) (fills_zero h)

end Ternary.Hawfinch
