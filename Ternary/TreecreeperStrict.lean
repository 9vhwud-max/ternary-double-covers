import Ternary.TreecreeperPrice

/-! An odd support witness gives strict surplus even with all point tests omitted. -/
namespace Ternary.Treecreeper
open Lower Chart
set_option maxHeartbeats 2860000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
theorem pure_case (p : FlareCut.Balanced A) (q : ∀ i, ¬Solo A i)
    (h : CheckAt A M 1) (r : Vein A B) : 2^d+1≤A.length+M.length := by
  have z := Jay.tests d A M p q h
  have := positive r
  unfold live at z;split at z <;> omega

theorem raise_step (ih : Firm d) : Firm (d+1) := by
  intro L U V p s h r
  by_cases m : ∃ i, Solo L i
  · obtain ⟨i,q,b⟩ := choose_cut (stages d) p s m h
    obtain ⟨z,mz,v,e⟩ := q
    have := List.length_pos_of_mem (free_mem mz e)
    by_cases t : Tri L i
    · apply combine ih p s h r i (k:=1) (by decide) (fun _ => t)
      unfold Enough live at b;split at b <;> omega
    apply combine ih p s h r i (k:=0) (by decide) (by simp)
    have y := (stages d).plain _ _ (LimeFree.evenSingles p i)
      (descend_series (child_free L i) s) 0 (by decide) (fresh p (each h i) t)
    unfold Enough live at y;split at y <;> omega
  exact pure_case p (fun i a => m ⟨i,a⟩) h r

theorem firm (d : Nat) : Firm d := by
  induction d with
  | zero =>
    intro L U V p _ h r
    exact pure_case p (fun i => Fin.elim0 i) h r
  | succ d ih => exact raise_step ih

end Ternary.Treecreeper
