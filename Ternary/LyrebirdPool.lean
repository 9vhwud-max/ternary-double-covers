import Ternary.LyrebirdIncoming

/-! Retain just the occurrences singleton throughout a prescribed set. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def pool (A : List (Box d)) : List (Fin d) → List (Box d)
  | [] => A
  | i::S => (pool A S).filter (fun b => decide (DawnMix.size (axis b i)=1))

def Stars (w : Window d) (S : List (Fin d)) := ∀ t∈S, axis w t=none

def Common (A : List (Box d)) (S : List (Fin d)) (j : Fin d) :=
  j∉S ∧ ∃ w, Hot A j w ∧ Stars w S

theorem mem_pool {S : List (Fin d)} {b : Box d} :
    b∈pool A S ↔ b∈A ∧ ∀ t∈S, ∃ v, axis b t=.one v := by
  have a (s : Side) : DawnMix.size s=1 ↔ ∃ v, s=.one v := by
    cases s <;> rename_i v <;> revert v <;> decide +kernel
  induction S with
  | nil => simp [pool]
  | cons t S ih =>
    simp only [pool,List.mem_filter,ih,decide_eq_true_eq,a,List.forall_mem_cons]
    grind

variable {n : Nat} {B : List (Box n)} {f : Fin n → Fin d} {r : Box d → Box n}
  {S : List (Fin d)}

structure Strip (A : List (Box d)) (S : List (Fin d))
    (B : List (Box n)) (f : Fin n → Fin d) (r : Box d → Box n) : Prop where
  frame : Frame A B f r
  rest : ∀ t, t∉S ↔ ∃ u, f u=t
  list : B=(pool A S).map r
  even : FlareCut.Balanced B
  windows : ∀ w, Stars w S → ∃ x : Window n, (∀ j, axis x j=axis w (f j)) ∧
    ∀ j, Hot A (f j) w → Hot B j x

theorem start (p : FlareCut.Balanced A) : Strip A [] A id id :=
  ⟨base_frame A,fun t => ⟨fun _ => ⟨t,rfl⟩,fun _ => List.not_mem_nil⟩,by simp [pool],
    p,fun w _ => ⟨w,fun _ => rfl,fun _ h => h⟩⟩

theorem reindex {f : Fin (n+1) → Fin d} {r : Box d → Box (n+1)} (i : Fin (n+1))
    (e : ∀ b k, axis (r b) k=axis b (f k)) (X : List (Box d)) :
    singles (X.map r) i =
     (X.filter (fun b => decide (DawnMix.size (axis b (f i))=1))).map
       (fun b => shrink (r b) i) := by
  induction X with
  | nil => rfl
  | cons b X ih =>
    have u : HaloAxis.flag i (r b)=2-DawnMix.size (axis b (f i)) := by
      unfold HaloAxis.flag;rw [e]
    rw [List.map_cons,show singles (r b :: X.map r) i =
      List.replicate (HaloAxis.flag i (r b)) (shrink (r b) i) ++ singles (X.map r) i by
      simp [singles],ih,u]
    rcases Flare.sizes (axis b (f i)) with a|a <;> simp [List.filter,a]

end Ternary.Lyrebird
