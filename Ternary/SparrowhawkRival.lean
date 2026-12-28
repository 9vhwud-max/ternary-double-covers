import Ternary.SparrowhawkBoundary

/-! A maximum singleton set must recur with different letters at a common probe. -/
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

theorem odd_witness (L : List (Box d)) (w : Window d) (h : total L (vol w)%2=1) :
    ∃ c∈L, vol w c%2=1 := by
  induction L with
  | nil => cases h
  | cons c L ih =>
    rw [total_cons] at h
    by_cases hv : vol w c%2=1
    · exact ⟨c,List.mem_cons_self,hv⟩
    obtain ⟨a,ha,he⟩ := ih (by omega)
    exact ⟨a,List.mem_cons_of_mem _ ha,he⟩

/-- Every label of maximum singleton count in a noncomplete component
has a different labelling of exactly the same positions, witnessed on
one common choice of all complementary letters. -/
theorem rival (h : Twice L) (hc : Whole L) (hn : ¬AllMeet L) (hb : b∈L)
    (hh : ∀ c∈L, pairs b≤pairs c) :
    ∃ z, let w := veil b (lettersAt z)
         tally (L.filter (like b)) z=1 ∧ total (L.filter (like b)) (vol w)=1 ∧
         total (L.filter (fun c => !(like b c))) (vol w)%2=1 ∧
         ∃ c∈L, Aligned (label b) (label c) ∧ label b≠label c ∧ vol w c%2=1 := by
  obtain ⟨z,hz⟩ := boundary_one h hc hn hb
  let w := veil b (lettersAt z)
  have ht : total (L.filter (like b)) (vol w)=1 := by
    have he := factor_profile b (lettersAt z) L
    rw [letters_count,hz] at he
    have hm (a t : Nat) (h : 1=a*t) : t=1 := by
      have hu : a≠0 := fun hz => by simp [hz] at h
      have hv : t≠0 := fun hz => by simp [hz] at h
      have hp := Nat.mul_le_mul_right t (show 1≤a by omega)
      rw [Nat.one_mul] at hp
      omega
    exact hm _ _ he
  have he := even h w
  have hp := List.filter_append_perm (like b) L
  have hd : total (L.filter (like b)) (vol w)+total (L.filter (fun c => !(like b c)))
      (vol w)=total L (vol w) := by
    simpa [total] using sums_perm hp (vol w)
  have hv : total (L.filter (fun c => !(like b c))) (vol w)%2=1 := by omega
  obtain ⟨c,hm,hw⟩ := odd_witness _ _ hv
  obtain ⟨hu,hg⟩ := List.mem_filter.mp hm
  have hf := forces b c (lettersAt z) (by change vol w c%2≠0;omega)
  exact ⟨z,hz,ht,hv,c,hu,hf.2 (hh c hu),by simpa [like] using hg,hw⟩

end Ternary.Sparrowhawk
