import Ternary.SparrowhawkGeometry

/-! Every label in a noncomplete component has a point of multiplicity one within the label. -/
namespace Ternary.Sparrowhawk
open Lower Chart
set_option maxHeartbeats 2670000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

open Rosefinch

theorem boundary_one (h : Twice L) (hc : Whole L) (hn : ¬AllMeet L)
    (hb : b∈L) : ∃ z, tally (L.filter (like b)) z=1 := by
  let C := L.filter (like b)
  let D := L.filter (fun t => !(like b t))
  have hp : L.Perm (C++D) := (List.filter_append_perm (like b) L).symm
  have hC : b∈C := by simp [C,like,hb]
  have hD : D≠[] := by
    intro hx
    have ha (a) (ha : a∈L) : Matches (label b) a := by
      have hm : a∈C := by simpa [hx] using hp.mem_iff.mp ha
      have he : label b=label a := of_decide_eq_true (List.mem_filter.mp hm).2
      rw [he];exact own a
    exact hn (fun u hu v hv => meet_template (ha u hu) (ha v hv))
  have ex : ∃ a∈C, ∃ c∈D, Meet a c := by
    apply Classical.byContradiction
    intro no
    exact hc C D hp (List.ne_nil_of_mem hC) hD
      (fun a ha c hc hm => no ⟨a,ha,c,hc,hm⟩)
  obtain ⟨a,ha,c,hc,z,h1,h2⟩ := ex
  have hh := h z
  rw [perm_hit hp,joined] at hh
  have := tally_mem ha h1
  have := tally_mem hc h2
  exact ⟨z,show tally C z=1 by omega⟩

def lettersAt : {d : Nat} → Point d → Window d
  | 0, _ => ()
  | _+1, x => (some x.1,lettersAt x.2)

theorem letters_hit (z : Point d) (b : Box d) : vol (lettersAt z) b=hit b z := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [vol,lettersAt,hit,ih]
    rfl

theorem letters_count (z : Point d) (L : List (Box d)) :
    total L (vol (lettersAt z))=tally L z := by
  have he : vol (lettersAt z)=(fun b => hit b z) := by funext b;exact letters_hit z b
  rw [he]
  rfl

theorem factor_profile (b : Box d) (w : Window d) (L : List (Box d)) :
    total (L.filter (like b)) (vol w) =
      factor b w * total (L.filter (like b)) (vol (veil b w)) := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.filter_cons]
    split
    · rename_i h
      have ht : label b=label c := of_decide_eq_true h
      rw [total_cons,total_cons,Nat.mul_add,match_total ht,ih]
    exact ih

end Ternary.Sparrowhawk
