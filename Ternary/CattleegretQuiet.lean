import Ternary.WheatearsOdd

/-! A surplus of one for every active complete mixed slice without induction assumptions. -/
namespace Ternary.Cattleegret
open Lower Chart
set_option maxHeartbeats 3290000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
/-- Every axis with a singleton side has been prescribed. -/
def Quiet (A : List (Box d)) (X : Path (Fin d)) :=
  ∀ k, Free X k → ¬Solo A k

theorem down (q : Quiet L ((j,u)::relabel (old j) X)) : Quiet (takeCut L j u) X := by
  intro i e t
  exact q _ (lift_free e j u) (solo_old (take_child _ _ _) t)

theorem tests (p : FlareCut.Balanced L) (q : Quiet L ((j,u)::relabel (old j) X))
    (h : Outer L U ((j,u)::relabel (old j) X)) : Outer (takeCut L j u) (takeCut U j u) X := by
  rintro w t ⟨k,f,y⟩
  have a := h _ (lift_along t j u) ⟨old j k,lift_free f j u,(old_window w j u k).trans y⟩
  cases u with
  | some v => exact pay_fixed L U j v w a
  | none =>
    apply Classical.byContradiction
    intro b
    exact q _ (lift_free f j none) (joint_solo (Weka.to_joint p (Weka.loss_spoke p a b y)))

theorem initial (p : FlareCut.Balanced A) (q : Quiet A [])
    (h : Outer A M []) :
    2^d+2*unit (0<A.length)≤A.length+M.length+1 := by
  have z : Jay.Pairs A := fun i => q i (by simp [Free])
  have t := Jay.tests d A M p z (end_tests h)
  unfold live at t
  unfold unit
  split <;> split at t <;> omega

theorem budget (s : Valid X) (p : FlareCut.Balanced A) (q : Quiet A X) (h : Outer A M X) :
    2^(d-X.length)+2*unit (0<mass id A X)≤mass id A X+mass id M X+1 := by
  induction d with
  | zero =>
    cases X with
    | nil => rw [mass_empty,mass_empty];exact initial p q h
    | cons b _ => exact Fin.elim0 b.1
  | succ d ih =>
    cases X with
    | nil => rw [mass_empty,mass_empty,List.length_nil,Nat.sub_zero];exact initial p q h
    | cons b Z =>
      obtain ⟨j,u⟩ := b
      obtain ⟨f,c⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path j f
      rw [mass_cut,mass_cut,List.length_cons,relabel_len,Nat.succ_sub_succ_eq_sub]
      exact ih (original (old_inj j) c) (take_even p j u) (down q) (tests p q h)

end Ternary.Cattleegret
