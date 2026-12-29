import Ternary.FrogmouthEliminate

/-! No imbalance when pair supports agree, even with different colours. -/
namespace Ternary.Frogmouth
open Lower Chart
set_option maxHeartbeats 3890000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Tuftedduck Scaup Stoneturner Saltator Turnstone
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def MixedAxis : {n : Nat} → Box n → Box n → Prop
  | 0,_,_ => False
  | _+1,(s,b),(t,c) => isPair s≠isPair t ∨ MixedAxis b c

theorem flip_mixed (p : MixedAxis b c) : MixedAxis c b := by
  induction d with
  | zero => exact False.elim p
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [MixedAxis] at p ⊢
    exact p.imp Ne.symm ih

theorem mixed_common (p : MixedAxis b c) : common b c<d := by
  induction d with
  | zero => exact False.elim p
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [MixedAxis] at p
    rw [common]
    rcases p with z|z
    · have a : s≠t := fun e => z (e ▸ rfl)
      have := depth_sum b c
      have := pairs_le b
      rw [show samePair s t=0 by simp [samePair,a]]
      omega
    have := ih z
    have := (column s t).2.2.2
    omega

theorem homogeneous (p : ¬MixedAxis b c) : headcount b c=joined b c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [MixedAxis] at p
    have r : isPair s=isPair t := Classical.byContradiction (fun u => p (.inl u))
    have z := ih (fun u => p (.inr u))
    have v : quad (first s t)=quad (both s t) := by
      clear p
      revert r
      cases s with
      | one i | omitOne i =>
        cases t with
        | one j | omitOne j => revert i j;decide +kernel
    obtain ⟨a,g,_⟩ := recurrent s t b c
    rw [a,g,z,v]

end Ternary.Frogmouth
