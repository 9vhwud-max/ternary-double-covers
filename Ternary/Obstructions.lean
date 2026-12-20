import Ternary.Verified
import Ternary.ActivePairRank
import Ternary.ActiveBlocks
import Ternary.Root
import Ternary.Diversity
import Ternary.Dispatch

/-! Simultaneous necessary conditions for a violation of the conjecture. -/
namespace Ternary
open Chart Active Projection

structure Obstructions {d : Nat} (L : List (Box d)) : Prop where
  dimension : 9 ≤ d
  largeComponent : ∃ i, 5 ≤ sumI (component L i)
  branching : ∃ c i, selected L (depth L) i c ∧ count L c = 0 ∧
    3 * Active.many L (depth L) i c < sumI (returning L i c)
  dependence : ¬ Blocks (carry L)
  moreHoles : filled L < holes L
  collision : ∀ {M}, 0 < M → ∀ w : Dispatch L M, 9*M^2*holes L < w.energy
  rootMatches : ∀ r : Point d, ∃ b ∈ L, 2 ≤ Root.agreement r b
  signatures : ∀ (p : Query d) (R : List (Box d)), Represents p L R →
    31^size p ≤ 25^size p * (d+1)^257 * R.length
  supports : 1024 ≤ d → ∀ R : List (Box d),
    (∀ b ∈ L, ∃ r ∈ R, SupportCode.support b = SupportCode.support r) →
    23^d < 20^d * R.length

theorem obstructions {d : Nat} {L : List (Box d)} (h : Double L)
    (small : L.length < 2^d) : Obstructions L := by
  have hn := Nat.not_le_of_lt small
  refine ⟨?_,?_,branching_required h small,fun he => hn (independent_blocks h he),
    ?_,fun hm w => w.collision_required h hm small,?_,fun _ _ e => Projection.many h e
      (Nat.le_of_lt small),?_⟩
  · by_cases hd : 1 ≤ d
    · exact Nat.le_of_not_lt fun hu =>
        hn (Nat.le_of_lt (through_eight_verified hd (by omega) h))
    have : d=0 := by omega
    subst d
    have : L = [] := List.eq_nil_of_length_eq_zero (by change L.length < 1 at small; omega)
    subst L
    have := h (); simp [tally] at this
  · apply Classical.byContradiction; intro no
    exact hn (small_components h (fun i => Nat.le_of_not_lt fun e => no ⟨i,e⟩))
  · obtain ⟨a,b⟩ := Dispatch.mass h
    have e := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (show 0<2 by decide) (n:=d))
    rw [← Nat.mul_pow] at e
    change 2^d * L.length < 4^d at e
    omega
  · intro r
    apply Classical.byContradiction; intro no
    exact hn (Nat.le_of_lt (Root.root_strict h r
      (fun b hb => Nat.le_of_not_lt fun e => no ⟨b,hb,e⟩)))
  · intro hd R hr
    exact Nat.lt_of_not_le fun hs => hn (Nat.le_of_lt (pair_threshold h hr hd hs))

end Ternary
