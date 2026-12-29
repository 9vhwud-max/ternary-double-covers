import Ternary.MonalStep

/-! Small covers of pressure windows restrict through both kinds of cuts. -/
namespace Ternary.Woodswallow
open Lower Chart
set_option maxHeartbeats 3030000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper Fernbird
variable {j : Fin (d+1)} {u : Cut} {k : Nat}
def Patch (A : List (Box d)) (i : Fin d) (k : Nat) :=
  ∃ Q : List (Box d), Q.length≤k ∧ ∀ x, Weka.Pressure A i x → 0<Active.count Q x

def Core (A : List (Box d)) (k : Nat) (i : Fin d) :=
  Solo A i ∧ ¬Patch A i k

theorem cut_length (L : List (Box (d+1))) (j : Fin (d+1)) (u : Cut) :
    (takeCut L j u).length≤L.length := by
  have z := take_price L j u (fun _ => 1)
  rw [total_const,Nat.one_mul] at z
  rw [z]
  clear z
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    rw [total_cons,List.length_cons]
    unfold shows at *;omega

theorem retain {i : Fin d} (h : Patch L (old j i) k) :
    Patch (takeCut L j u) i k := by
  obtain ⟨Q,e,t⟩ := h
  refine ⟨takeCut Q j u,Nat.le_trans (cut_length _ _ _) e,?_⟩
  intro x a
  rw [←count_cut]
  exact t _ (Weka.upwards a)

theorem inherit_core {i : Fin d} (h : Core (takeCut L j u) k i) :
    Core L k (old j i) :=
  ⟨solo_old (take_child _ _ _) h.1,fun a => h.2 (retain a)⟩

theorem insert_box (b : Box d) (j : Fin (d+1)) (s : Side) :
    axis (extendAt b j s) j=s ∧ shrink (extendAt b j s) j=b := by
  induction d with
  | zero => rw [show j=0 by omega];exact ⟨rfl,rfl⟩
  | succ d ih =>
    cases j using Fin.cases with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have t := ih b.2 j
      exact ⟨t.1,Prod.ext rfl t.2⟩

theorem pad (Q : List (Box d)) (j : Fin (d+1)) :
    singles (Q.map fun b => extendAt b j (Side.one 0)) j=Q := by
  induction Q with
  | nil => rfl
  | cons b Q ih =>
    have a := insert_box b j (.one 0)
    have e : HaloAxis.flag j (extendAt b j (.one 0))=1 := by rw [flag_equal,a.1];rfl
    simp only [List.map_cons,singles,List.flatMap_cons,e,List.replicate_one,a.2] at *
    rw [ih];rfl

end Ternary.Woodswallow
