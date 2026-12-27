import Ternary.UplandSlice

namespace Ternary.Upland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Active Active.Refine
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {x : Window d} {i : Fin d} {P Q : Window d → Prop}

/-! Every proper cut has a simultaneous private deficit. -/

section
def Inside (B A : Fin d → Prop) := ∀ j, B j → A j
structure Smaller (B A : Fin d → Prop) : Prop where
  sub : Inside B A
  gap : ∃ i, A i ∧ ¬B i

theorem narrower (t : Smaller B A) : width B < width A := by
  classical
  obtain ⟨i,hi,hn⟩ := t.gap
  have hm (j : Fin d) : (if B j then 1 else 0) + (if j=i then 1 else 0) ≤
      (if A j then 1 else 0 : Nat) := by
    by_cases hj : j=i
    · subst j; simp [hi,hn]
    by_cases h : B j
    · simp [h,t.sub j h,hj]
    simp [h,hj]
  have := sumI_mono hm
  rw [sumI_add,sumI_delta] at this
  exact this

theorem withstand (s : Critical L A P) (t : Smaller B A) (w : ClosedOn L B Q) :
    cells (part Q (Lit L B)) ≤ bill L (part Q (Lit L B)) := by
  apply Nat.le_of_not_lt
  intro hu
  have ht : Scene L B (part Q (Lit L B)) := by
    refine ⟨fun _ p => p.2,?_,hu⟩
    intro i a v b u p
    exact ⟨w i a v b u p.1,i,a,by rw [field_self,b]⟩
  exact Nat.not_le_of_lt (narrower t) (s.least _ _ ht)

def privatePart (L : List (Box d)) (P : Window d → Prop) (B : Fin d → Prop) :=
  away P (Lit L B)

theorem reserve (s : Critical L A P) (t : Smaller B A) :
    cells P + bill L (privatePart L P B) ≤ bill L P + cells (privatePart L P B) := by
  have w : ClosedOn L B P := fun i hi => s.links i (t.sub i hi)
  have hu := withstand s t w
  obtain ⟨hv,hb⟩ := pieces L P (Lit L B)
  unfold privatePart
  omega

def restAxes (A B : Fin d → Prop) (i : Fin d) := A i ∧ ¬B i

theorem reverse_cut (t : Smaller B A) (g : ∃ j, B j) :
    Smaller (restAxes A B) A := by
  obtain ⟨j,hj⟩ := g
  exact ⟨fun _ h => h.1,j,t.sub j hj,fun h => h.2 hj⟩

theorem boundary (s : Critical L A P) (t : Smaller B A) (g : ∃ j, B j) :
    ∃ i x u, restAxes A B i ∧ privatePart L P B x ∧
      field L i x % 2 = 1 ∧ Lit L B (put x i u) := by
  apply Classical.byContradiction
  intro no
  have he := reserve s t
  have hs := s.shortfall
  have hh : Scene L (restAxes A B) (privatePart L P B) := by
    refine ⟨?_,?_,by omega⟩
    · intro v hv
      obtain ⟨i,hi,hu⟩ := s.lit v hv.1
      exact ⟨i,⟨hi,fun ht => hv.2 ⟨i,ht,hu⟩⟩,hu⟩
    · intro i hi v hv u hx
      exact ⟨s.links i hi.1 v hv u hx.1,fun hy => no ⟨i,v,u,hi,hx,hv,hy⟩⟩
  exact Nat.not_le_of_lt (narrower (reverse_cut t g)) (s.least _ _ hh)
end

/-! Restricted strong connectivity on one witness. -/

section
/-- Walks use only changes witnessed within P and positive switches
from a zero field value to a one. -/
inductive Reach (L : List (Box d)) (A : Fin d → Prop) (P : Window d → Prop)
    (i : Fin d) : Fin d → Prop where
  | start : Reach L A P i i
  | step {j k x u} : Reach L A P i j → A j → A k → P x →
      field L j x % 2 = 1 → field L k x % 2 = 0 →
      field L k (put x j u) % 2 = 1 → Reach L A P i k

theorem connected (s : Critical L A P) {j : Fin d} (hi : A i) (hj : A j) :
    Reach L A P i j := by
  apply Classical.byContradiction
  intro hn
  let B := fun k => A k ∧ ¬Reach L A P i k
  have t : Smaller B A :=
    ⟨fun _ h => h.1,i,hi,fun h => h.2 .start⟩
  obtain ⟨r,v,u,hr,hv,hg,k,hk,hf⟩ := boundary s t ⟨j,hj,hn⟩
  have hp : Reach L A P i r :=
    Classical.byContradiction (fun h => hr.2 ⟨hr.1,h⟩)
  have h0 : field L k v % 2 ≠ 1 := fun e => hv.2 ⟨k,hk,e⟩
  exact hk.2 (.step (x:=v) (u:=u) hp hr.1 hk.1 hv.1 hg (by omega) hf)

theorem path_of_reach {j : Fin d} (r : Reach L A P i j) : Active.Path L i j := by
  induction r with
  | start => exact .nil i
  | @step j k x u _ _ _ _ he hz ho ih =>
    exact .step ih ⟨x,u,he,by omega⟩

theorem same_component (s : Critical L A P) {j : Fin d} (hi : A i) (hj : A j) :
    component L i j = 1 := by
  classical
  exact ite_eq_left ⟨path_of_reach (connected s hi hj),path_of_reach (connected s hj hi)⟩
end

end Ternary.Upland
