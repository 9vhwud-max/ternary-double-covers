import Ternary.PomarineConflict

/-! A gap at surplus one for unassigned templates. -/
namespace Ternary.Pomarine
open Lower Chart
set_option maxHeartbeats 2690000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem strength (d : Nat) : Strong d := by
  induction d with
  | zero =>
    intro L M T _ _ _ _ hm
    exact False.elim (hm ⟨(),fun _ _ => trivial⟩)
  | succ d ih =>
    intro B P S hs hd ht hk hm
    by_cases hu : Unique B
    · exact one_cost hs hu hd ht hk hm
    obtain ⟨r,hr,ho,hp,hl⟩ := first_slot hd hu
    have hh := four_conflict ih (even_move r hs) (turn r (standard hd))
      (rotated r hr ht) ho hp hl (by simpa using hk)
    simpa using hh

theorem two_extra (h : DawnMix.Mixed L M) (hd : Uses L T) (hk : T.length≤4)
    (hm : Many L) : 2^d+2≤L.length+M.length := by
  have hs := even (mixed_even h)
  have ht : DawnMix.Mixed [L].flatten M := by simpa using h
  exact strength d hs hd (mixed_filled ht (solo hs)) hk hm

/-- Contrapositive: at surplus one, the ordinary boxes either use
a single label or need at least five. -/
theorem gap (h : DawnMix.Mixed L M) (hd : Uses L T)
    (hn : L.length+M.length≤2^d+1) :
    (∃ e : Sheet d, ∀ b∈L, Matches e b) ∨ 5≤T.length := by
  by_cases hm : Many L
  · right
    by_cases hk : T.length≤4
    · have := two_extra h hd hk hm
      omega
    omega
  exact .inl (Classical.byContradiction hm)

end Ternary.Pomarine
