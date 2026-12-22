import Ternary.KiteFaceHue

namespace Ternary.KiteFace
open Lower Chart DawnMix HaloAxis SupportCode Beacon CometInd
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+1))}

theorem divide (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (f : Box (d+1) → Nat) :
    total A f = total (hue A i 0) f + total (hue A i 1) f + total (hue A i 2) f := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have a := ih (fun c m => all c (List.mem_cons_of_mem _ m))
    obtain ⟨v,e⟩ := all b List.mem_cons_self
    rcases (show ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2 by decide) v with rfl|rfl|rfl <;>
      simp [hue,e] at a ⊢ <;> omega

private theorem shrinkPos (b : Box (d+1)) (t : Point (d+1)) (i : Fin (d+1))
    (p : hit b t ≠ 0) : hit (shrink b i) (shrink t i) = 1 := by
  have e (b : Box (d+1)) (t : Point (d+1)) (i : Fin (d+1)) :
      hit b t = (axis b i).hit (axis t i) * hit (shrink b i) (shrink t i) := by
    clear p
    induction d with
    | zero => rw [show i=0 by omega];rfl
    | succ n ih =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change b.1.hit t.1 * hit b.2 t.2 =
          (axis b.2 j).hit (axis t.2 j) * (b.1.hit t.1 * hit (shrink b.2 j) (shrink t.2 j))
        rw [ih b.2 t.2 j,Nat.mul_left_comm]
  rcases CometCore.hitBit (shrink b i) (shrink t i) with z|z
  · rw [e b t i,z,Nat.mul_zero] at p;contradiction
  exact z

theorem pairAbsent {b c : Box (d+1)} (i : Fin (d+1))
    (q : ∀ x, K [b,c] i x ≤ 1) : ¬live b c := by
  rintro ⟨t,u⟩
  unfold inter at u
  have e := shrinkPos b t i (fun e => u (by rw [e,Nat.zero_mul]))
  have f := shrinkPos c t i (fun e => u (by rw [e,Nat.mul_zero]))
  have a : Active.count [shrink b i,shrink c i] (Foot.Mixed.pointWindow (shrink t i)) ≤ 1 :=
    q _
  rw [Foot.Mixed.point_count] at a
  simp [tally,e,f] at a

private theorem missingIn (i : Fin (d+1)) (v : Fin 3) (k : (hue A i v).length=2)
    (u : ∀ x, K (hue A i v) i x ≤ 1) :
    2 ≤ total (hue A i v) (fun b => total A (Kite.miss b)) := by
  have l : ∀ b ∈ hue A i v, b ∈ A := fun b m => (List.mem_filter.mp m).1
  generalize hue A i v = L at *
  cases L with
  | nil => simp at k
  | cons b L =>
    cases L with
    | nil => simp at k
    | cons c L =>
      have e : L=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at k;omega)
      subst L
      have n := pairAbsent i u
      have m : ¬live c b := by rw [Kite.flip];exact n
      have a := member (Kite.miss b) (l c (by simp))
      have g := member (Kite.miss c) (l b (by simp))
      rw [Kite.miss,ite_eq_right n] at a
      rw [Kite.miss,ite_eq_right m] at g
      simp only [total_cons,total_nil];omega

theorem seven (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (s : A.length=7) : CometInd.edges A < 20 := by
  have t (v : Fin 3) :
      6 ≤ 2*(hue A i v).length + total (hue A i v) (fun b => total A (Kite.miss b)) := by
    obtain ⟨a,b⟩ := width lo h bad i all v
    by_cases e : (hue A i v).length=2
    · have := missingIn i v e (b e);omega
    omega
  have e := divide i all (fun _ => 1)
  simp only [total_const,Nat.one_mul] at e
  have m := Kite.missing A
  rw [divide i all (fun b => total A (Kite.miss b)),s] at m
  have t0 := t 0;have t1 := t 1;have t2 := t 2
  grind

end Ternary.KiteFace
