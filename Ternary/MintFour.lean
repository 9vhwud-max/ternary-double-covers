import Ternary.MintFourGap
import Ternary.LimeHalf

namespace Ternary.MintFour
open Lower Chart CometCore CometInd Beacon SupportCode Active Active.Refine
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2200000
variable {d : Nat} {L : List (Box d)} {a b c e : Box d}

private theorem repeated (p : ∀ t, tally [a,b,c,e] t % 2 = 0)
    (repeatHit : a=c ∨ b=c ∨ a=e ∨ b=e) : CometCore.weight [a,b,c,e] ≤ 2*2^d := by
  obtain ⟨u,v,w,h⟩ : ∃ u v w : Box d, ∀ f : Box d → Nat,
      total [a,b,c,e] f = 2*f u + total [v,w] f := by
    rcases repeatHit with r|r|r|r
    · subst c
      exact ⟨a,b,e,by intro f;simp only [total_cons,total_nil];omega⟩
    · subst c
      exact ⟨b,a,e,by intro f;simp only [total_cons,total_nil];omega⟩
    · subst e
      exact ⟨a,b,c,by intro f;simp only [total_cons,total_nil];omega⟩
    · subst e
      exact ⟨b,a,c,by intro f;simp only [total_cons,total_nil];omega⟩
  have t (y : Point d) : tally [v,w] y % 2 = 0 := by
    have q : tally [a,b,c,e] y = 2*hit u y + tally [v,w] y := h (fun b => hit b y)
    have := p y;omega
  have q (x : Window d) : bit [a,b,c,e] x ≤ oddHit x u + bit [v,w] x := by
    unfold bit oddHit;rw [h];omega
  have z := census_mono 1 1 q
  rw [census_add,odd_count] at z
  have k := LimeHalf.density t
  change 6*CometCore.weight [v,w] ≤ 2^d * 6 at k
  unfold CometCore.weight at *
  omega

private theorem noCommon (zero : jointSize a b = 0) (x : Window d) :
    oddHit x a + oddHit x b ≤ 1 := by
  have u : oddHit x a * oddHit x b ≤ jointSize a b :=
    point_lower (fun y => oddHit y a * oddHit y b) x
  have v (y : Box d) : oddHit x y ≤ 1 := by unfold oddHit;omega
  have := v a;have := v b
  rcases Nat.eq_zero_or_pos (oddHit x a) with j|j
  · omega
  rw [show oddHit x a=1 by omega,Nat.one_mul] at u;omega

theorem separated (p : ∀ t, tally [a,b,c,e] t % 2 = 0)
    (zero : jointSize a b = 0) : 3*CometCore.weight [a,b,c,e] ≤ 8*2^d := by
  have h : Twice [a,b,c,e] := by
    intro t
    have v : count [a,b] (Foot.Mixed.pointWindow t) ≤ 1 := by simp [count,noCommon zero]
    rw [Foot.Mixed.point_count] at v
    have := p t;have := hitBit c t;have := hitBit e t
    simp [tally] at *
    omega
  have m := LimeHue.twoMiss [c,e] h (noCommon zero)
  have k : CometInd.edges [a,b,c,e] ≤ 4 := by
    simp only [List.length_cons,List.length_nil] at m;omega
  have q := CometCore.density h
  rw [Nat.mul_comm 8]
  exact Nat.le_trans q (Nat.mul_le_mul_left _ (show [a,b,c,e].length + CometInd.edges [a,b,c,e] ≤ 8 by
    simp only [List.length_cons,List.length_nil];omega))

theorem bound (p : ∀ t, tally L t % 2 = 0) (r : L.Perm [a,b,c,e])
    (low : 4*Beacon.jointSize a b < 2^d) : 3*CometCore.weight L ≤ 8*2^d := by
  have t (y : Point d) : tally [a,b,c,e] y % 2 = 0 := by rw [←KiteCore.tallyPerm r];exact p y
  have y : CometCore.weight L = CometCore.weight [a,b,c,e] := by
    unfold CometCore.weight;apply congrArg (census 1 1);funext x
    rw [bit,bit,←mass_tally,←mass_tally,funext (KiteCore.tallyPerm r)]
  rw [y]
  rcases Nat.eq_zero_or_pos (jointSize a b) with u|u
  · exact separated t u
  have := repeated t (repeatBox t low u)
  omega

end Ternary.MintFour
