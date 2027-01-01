import Ternary.AsphodelChannelsTotal

/-! Count indicators with no three distinct witnesses. -/
namespace Ternary.AsphodelBucket
open Cycle Lift
set_option maxHeartbeats 16770000
set_option maxRecDepth 16776

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelPulse AsphodelTrit AsphodelLetter AsphodelRemainderPair
open AsphodelChoice AsphodelPathsPair
variable {d : Nat} {L : List (Box d)} {z v : Window d} {i j k l : Fin d}
open AsphodelChannels
theorem two_places (P : Fin d → Prop) (f : Fin d → Nat)
    (h : ∀ k, f k≤1) (miss : ∀ k, ¬P k → f k=0)
    (ex : ∀ k l m, k≠l → k≠m → l≠m → P k → P l → P m → False) :
    sumI f≤2 := by
  by_cases a : ∃ k, P k
  case neg =>
    have z (k : Fin d) := miss k (fun p => a ⟨k,p⟩)
    rw [funext z,sumI_zero];decide
  obtain ⟨k,p⟩ := a
  by_cases b : ∃ l, k≠l ∧ P l
  case neg =>
    have t := sumI_mono (fun m => show f m≤(if m=k then 1 else 0) from by
      split
      · exact h m
      next u => rw [miss m (fun q => b ⟨m,Ne.symm u,q⟩)];omega)
    rw [sumI_delta] at t;omega
  obtain ⟨l,kl,q⟩ := b
  have t := sumI_mono (fun m =>
    show f m≤(if m=k then 1 else 0)+(if m=l then 1 else 0) from by
      have w := h m
      split
      · omega
      next a =>
        split
        · omega
        next b => rw [miss m (ex _ _ _ kl (Ne.symm a) (Ne.symm b) p q)];omega)
  rw [sumI_add,sumI_delta,sumI_delta] at t
  exact t

end Ternary.AsphodelBucket
