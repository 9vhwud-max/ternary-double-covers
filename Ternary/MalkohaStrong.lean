import Ternary.WoodswallowLight

/-! Admissible strongly connected sets lift into the parent pressure graph. -/
namespace Ternary.Malkoha
open Lower Chart
set_option maxHeartbeats 3040000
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
/-- Connectivity in the induced directed graph on the named vertices. -/
def Links (E : Fin n → Fin n → Prop) :=
  ∀ R : Fin n → Prop, (∃ i, R i) → (∀ i j, R i → E i j → R j) → ∀ j, R j

inductive Walk (E : Fin n → Fin n → Prop) (i : Fin n) : Fin n → Prop where
  | start : Walk E i i
  | step {a b} : Walk E i a → E a b → Walk E i b

theorem connected (E : Fin n → Fin n → Prop) : Links E ↔ ∀ i j, Walk E i j := by
  constructor
  · intro h i
    exact h (Walk E i) ⟨i,.start⟩ (fun _ _ v t => .step v t)
  rintro h r ⟨i,y⟩ a j
  have w := h i j
  induction w with
  | start => exact y
  | step _ e z => exact a _ _ z e

def Strong (A : List (Box d)) (f : Fin n → Fin d) :=
  Links (fun i j => Weka.Spoke A (f i) (f j))

/-- Only the cardinalities of strongly connected induced subgraphs
need the local price statement. -/
def Sized (A : List (Box d)) (P : Fin d → Prop) (T : Nat → Prop) :=
  ∀ n, 0<n → ∀ f : Fin n → Fin d, (∀ i j, f i=f j → i=j) →
    (∀ i, P (f i)) → Strong A f → T n

def Width (A : List (Box d)) (P : Fin d → Prop) (w : Nat) :=
  Sized A P (fun n => n≤w)

def Admissible (A : List (Box d)) (P : Fin d → Prop) := Sized A P Crane.Standard

theorem through_four {P : Fin d → Prop} (h : Width A P 4) : Admissible A P :=
  fun n b g a y t => Crane.small b (h n b g a y t)

theorem kept {T : Nat → Prop} (h : Sized L (Core L k) T) :
    Sized (takeCut L j u) (Core (takeCut L j u) k) T := by
  intro n b g a y t
  refine h n b (fun i => old j (g i)) (fun i l e => a _ _ (old_inj j _ _ e))
    (fun i => inherit_core (y i)) ?_
  intro r v w
  exact t r v fun i l x e => w i l x (Weka.moves e)

end Ternary.Malkoha
