import Ternary.MoorhenPuncture

/-! An actual pair of omissions specifies a full row or column. -/
namespace Ternary.Moorhen
open Lower Chart
set_option maxHeartbeats 5870000
set_option maxRecDepth 5876

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}

theorem listed (hb : b∈L) (ha : Appears I v b) : label b∈rows I v L := by
  induction L with
  | nil => contradiction
  | cons e l ih =>
    rcases List.mem_cons.mp hb with rfl|h
    · rw [rows,ite_eq_left ha]; exact List.mem_cons_self
    rw [rows]
    split
    · exact List.mem_cons_of_mem _ (ih h)
    exact ih h

theorem known_pair (h : Double L) (ij : i≠j) (f : Firm L [i,j] v)
    (ai : tick L v i=1) (aj : tick L v j=1)
    (hb : b∈units L v) (bi : omission (axis b i)=a) (bj : omission (axis b j)=t) :
    1 ≤ miss (half2 L v i j) a t := by
  obtain ⟨x,hx⟩ := letter (tick_live ai)
  obtain ⟨y,hy⟩ := letter (tick_live aj)
  obtain ⟨m,e⟩ := List.mem_filter.mp hb
  have ha : Appears [i,j] v b := by
    refine ⟨triple i j x y y,?_⟩
    rw [stamp_pair ij]
    simp only [square,child,←hy,←hx,put_back]
    exact of_decide_eq_true e
  rw [miss_count (row_read h ij f)]
  unfold omitted
  have q := total_at (fun w : Row => 1 * pinAt (w i.val) a * pinAt (w j.val) t) (listed m ha)
  simpa only [read_label,bi,bj,pinAt,ite_true,Nat.mul_one] using q

theorem orient (h : Double L) (ij : i≠j) (f : Firm L [i,j] v)
    (ai : tick L v i=1) (aj : tick L v j=1)
    (hb : b∈units L v) (bi : omission (axis b i)=a) (bj : omission (axis b j)=t) :
    (∀ w, countAt L (square v i j a w)=2) ∨
    (∀ w, countAt L (square v j i t w)=2) := by
  have hp := two_plane h ij f
  have hg := hp.near (punctured h ij f ai aj) a t
  have hs := known_pair h ij f ai aj hb bi bj
  have hu := hg.2.2.1
  rcases hg.2.2.2.2 (by omega) with e|e
  · exact .inl (fun w => by rw [raw h,hp.largeH e,Nat.mul_one])
  exact .inr (fun w => by rw [←swap_plane ij,raw h,hp.largeV e,Nat.mul_one])

end Ternary.Moorhen
