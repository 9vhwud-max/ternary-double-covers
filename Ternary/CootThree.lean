import Ternary.CootRound

/-! A three-slot subroutine charging the actual outstanding sheets. -/
namespace Ternary.Coot
open Lower Chart
set_option maxHeartbeats 2650000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}

theorem allowance (d : Nat) : Good d := by
  induction d with
  | zero =>
    intro A M R T hs _ ht _
    have := endpoint hs ht
    unfold Limit
    rw [Nat.pow_zero]
    omega
  | succ d ih =>
    intro V P Q S hs hd ht hh
    obtain ⟨r,U,hr,ha,hu,hm⟩ := arrange_first Q
    obtain ⟨hc,hg,hw⟩ := transported r hr hd hs ht
    have hf : Filled (move r V) (P.map r.box) U := by
      intro w
      exact (hw w).imp (hm w) id
    have := step_ready ih hg hc hf (by rw [List.length_map];omega) ha
    obtain ⟨h1,h2⟩ := accounts r V P
    unfold Limit at this ⊢
    rw [h1,h2] at this
    omega

end Ternary.Coot
