import Ternary.BluehoodOmission

/-! Keep only pair marks that cannot reach the intersection. -/
namespace Ternary.Redcrest
open Lower Chart
set_option maxHeartbeats 5900000
set_option maxRecDepth 5906

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen
open Olivewing
open Bluehood

def Keep (z : Window d) (j k l : Fin d) (b : Box d) : Prop :=
  Wide [j,k,l] b ∧ (axis z k=some (omission (axis b k)) ∨
    axis z l=some (omission (axis b l)))

noncomputable def screen (L : List (Box d)) (z : Window d) (j k l : Fin d) :=
  L.filter (fun b => decide (Keep z j k l b))

theorem screen_symm (L : List (Box d)) (z : Window d) (j k l : Fin d) :
    screen L z j k l=screen L z j l k := by
  unfold screen
  apply List.filter_congr
  intro b _
  have e : Keep z j k l b ↔ Keep z j l k b := by
    unfold Keep Wide
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind
  simp only [e]

theorem screen_cap (L : List (Box d)) (z : Window d) (j k l : Fin d) (c : Window d) :
    countAt (screen L z j k l) c ≤ countAt L c := by
  rw [←count_marks,←count_marks]
  exact filter_mass ..

theorem checked {w : Window d} (hb : b∈units (screen L z j k l) w) : Keep z j k l b :=
  of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hb).1).2

theorem screen_shift {w : Window d} (t : ∀ b∈units L v,
    Keep z j k l b ∧ b∈units L w) :
    countAt L v ≤ countAt (screen L z j k l) w := by
  have e : units L v =
      (units (screen L z j k l) w).filter (fun b => decide (vol v b=1)) := by
    unfold units screen
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro b hb
    by_cases q : vol v b=1
    · obtain ⟨g,m⟩ := t b (recorded hb q)
      have s := of_decide_eq_true (List.mem_filter.mp m).2
      simp [s,g,q]
    simp [q]
  unfold countAt
  rw [e]
  exact List.filter_sublist.length_le

theorem avoid (hb : b∈units L v) (s : isPair (axis b k)=1) :
    axis v k ≠ some (omission (axis b k)) := by
  intro e
  have p := vol_compatible (of_decide_eq_true (List.mem_filter.mp hb).2) k
  rw [e] at p
  have ne : ∀ a : Side, isPair a=1 → overlap (some (omission a)) a≠1 := by
    intro a
    cases a with
    | one _ => intro g; contradiction
    | omitOne t => revert t; decide
  exact ne _ s p

theorem screen_blank {w : Window d} (hk : axis w k=axis z k) (hl : axis w l=axis z l) :
    countAt (screen L z j k l) w=0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨b,m⟩ := List.exists_mem_of_length_pos (show 0<(units (screen L z j k l) w).length from pos)
  obtain ⟨g,e|e⟩ := checked m
  · exact avoid m (g k (by simp)) (hk.trans e)
  exact avoid m (g l (by simp)) (hl.trans e)

end Ternary.Redcrest
