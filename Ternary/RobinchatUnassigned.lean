import Ternary.RobinchatBalance

/-! Removing the template-by-template evenness hypothesis altogether. -/
namespace Ternary.Robinchat
open Lower Chart
set_option maxHeartbeats 2680000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem unordered (d : Nat) : Allowed d := by
  induction d with
  | zero =>
    intro L M T R x hs _ ht _ _
    have := endpoint (solo hs) ht
    unfold Price
    rw [Nat.pow_zero]
    omega
  | succ d ih =>
    intro B P S Q x hs hd ht hh he
    by_cases hu : Unique B
    · exact unique_price hs hu hd ht hh he
    obtain ⟨r,hr,ho,hp⟩ := choose hd hu
    have hx : Enough ((S.map widen).map r.tag).length (Q.map r.tag) x := by
      have hl := cut_bound ((S.map widen).map r.tag) none
      have h2 := (no_full ho).1
      simp only [List.length_map] at hl
      have hs' : 2≤S.length := by omega
      have hm := he.2.2
      unfold Enough
      simp only [List.length_map]
      exact ⟨fun _ => by omega,by omega,hm⟩
    have hv := opposed ih (even_move r hs) (turn r (standard hd)) (rotated r hr ht)
      (by simpa using hh) hx ho hp
    unfold Price at hv ⊢
    simpa [groups,size,flag_move] using hv

/-- No evenness within each template class. Pointwise evenness is
required only of the union of the ordinary occurrences. -/
theorem four_unassigned (h : DawnMix.Mixed L M) (hd : Uses L T) (ht : T.length≤4) :
    2^d+Greylag.live L≤L.length+M.length := by
  have hs := even (mixed_even h)
  have hm : DawnMix.Mixed [L].flatten M := by simpa using h
  have hh := unordered d (x:=0) hs hd (mixed_filled hm (solo hs)) ht (by simp [Enough])
  simpa [Price,groups,size] using hh

theorem no_four (h : DawnMix.Mixed L M) (hn : L≠[]) (hk : L.length+M.length≤2^d)
    (hd : Uses L T) : 5≤T.length := by
  by_cases ht : T.length≤4
  · have hh := four_unassigned h hd ht
    simp [Greylag.live,hn] at hh
    omega
  omega

end Ternary.Robinchat
