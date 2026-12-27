import Ternary.IcterinePay

/-! The strict mixed bound under the rich-direction cap. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Floor (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → Cap A → Fills A M → Enough A M 0

theorem fixed_floor (ih : Floor d) (p : FlareCut.Balanced L) (c : Cap L)
    (h : Fills L U) (i : Fin (d+1)) (a : Fin 3) :
    Enough (restrictList L i a) (restrictList U i a) 0 :=
  ih _ _ (LimeProfile.fixed p i a) (cap_child (child_fixed L i a) c)
    (fun x => pay_fixed L U i a x (h _))

theorem light_floor (ih : Floor d) (p : FlareCut.Balanced L) (c : Cap L)
    (h : Fills L U) (m : Solo L i) {v : Fin 3} (hv : pop L i v≤3) : Enough L U 0 := by
  have free (w) : Enough (singles L i) (singles U i) (pop L i w) := by
    have g := ih _ _ (LimeFree.evenSingles p i) (cap_child (child_free L i) c)
      (Umbra.glue p h i w)
    unfold Enough at *
    rw [List.length_append,LimeFree.hueSize] at g
    rw [pop_hue];omega
  by_cases t : Tri L i
  · apply settle i (fixed_floor ih p c h i) (free v)
    have := reach_all t m
    have : live L≤1 := by unfold live;split <;> decide
    omega
  obtain ⟨a,ha⟩ := no_hue t
  apply settle i (fixed_floor ih p c h i) (free a)
  have := reach_base L i
  omega

theorem capped (d : Nat) : Floor d := by
  induction d with
  | zero =>
    intro A M p _ h
    exact at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h)
  | succ d ih =>
    intro L U p c h
    rcases light_or_all (A:=L) with ⟨i,m,v,hv⟩|r
    · exact light_floor ih p c h m hv
    by_cases s : ∃ i, Solo L i
    · obtain ⟨i,hi,T,targets,len,price⟩ := two_targets p c r s
      have low (k) (hk : k∈T) : singlesAt L k≤5 := Nat.le_trans (c k (price k hk)) (by decide)
      have g := free_payment p h targets low (Nat.le_trans (c i hi) (by decide))
      have tri : Tri L i := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨v,hv⟩ := no_hue hn
        have := hi.2 v
        omega
      apply settle i (fixed_floor ih p c h i) g
      have := reach_all tri hi.1
      have : live L≤1 := by unfold live;split <;> decide
      omega
    exact narrow_floor p (fun i m => (s ⟨i,m⟩).elim) h

end Ternary.Icterine
