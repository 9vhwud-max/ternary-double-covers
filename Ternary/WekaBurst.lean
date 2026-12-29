import Ternary.WekaLoss

/-! The replacement conclusion on a guarded path, assuming the three bounds only below the root. -/
namespace Ternary.Weka
open Lower Chart
set_option maxHeartbeats 3000000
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
open Broadbill Fernbird
theorem end_full (r : Guard A []) (g : Matched A M [])
    (c : mass id A [] + mass id M [] < 2^(d-([] : Path (Fin d)).length)) : False := by
  have h : Fills A M := fun w => g w (by simp [Along])
  have e := (r.start rfl).plain M 0 (by decide) (fills_zero h)
  rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero] at c
  unfold Enough at e;omega

theorem burst (s : Valid X) (r : Guard A X) (t : Safe A M X) (g : Matched A M X)
    (w : mass id A X + mass id M X < 2^(d-X.length)) : Goawaybird.Burst A M X := by
  induction d with
  | zero =>
    cases X with
    | nil => exact (end_full r g w).elim
    | cons a _ => exact Fin.elim0 a.1
  | succ d ih =>
    cases X with
    | nil => exact (end_full r g w).elim
    | cons a Z =>
      obtain ⟨i,u⟩ := a
      obtain ⟨m,h⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path i m
      have v := original (old_inj i) h
      have c := empty s r t w
      rw [mass_cut] at c
      rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub] at w
      by_cases b : Matched (takeCut A i u) (takeCut M i u) Y
      · exact Goawaybird.inherits (ih v (descend r) (safe r t) b w)
      cases u with
      | some a => exact (b (Goawaybird.keep_letter g)).elim
      | none => exact rise v r t g c b

end Ternary.Weka
