import Ternary.MintSixBase
import Ternary.MintFour

/-! The six-box balanced profile admits a quarter-unit discount. -/
namespace Ternary.MintSix
open Lower Chart DawnMix CometCore HaloAxis SupportCode Beacon KiteFace
set_option maxHeartbeats 2400000
variable {d : Nat} {A : List (Box (d+1))}

theorem bound (p : ∀ t, tally A t % 2 = 0)
    (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (profile : ∀ v, (hue A i v).length=2) :
    4*CometCore.weight A ≤ 21*2^(d+1) := by
  let W (v) := CometCore.weight (restrictList A i v)
  have s : CometCore.weight A = freeCost A i + sum3 W := LimeHue.splitWeight A i
  have u : freeCost A i ≤ 2*2^d := by
    obtain ⟨a,b,r⟩ := two i (profile 0)
    have := common p i all r;omega
  have t (v : Fin 3) : W v ≤ 3*2^d ∧ (3*2^d < 2*freeCost A i → 3*W v ≤ 8*2^d) := by
    obtain ⟨j,k,r⟩ : ∃ j k : Fin 3, v ≠ j ∧ v ≠ k ∧ j ≠ k := by revert v;decide
    obtain ⟨a,b,g⟩ := two i (profile j)
    obtain ⟨c,e,h⟩ := two i (profile k)
    have w : (restrictList A i v).Perm [a,b,c,e] := by
      have m := fixed i all r.1 r.2.1 r.2.2
      rw [g,h] at m;exact m
    have m := LimeProfile.fixed p i v
    constructor
    · have z : (restrictList A i v).length=4 := w.length_eq
      have l := Lime.evenRate m (by omega)
      rw [z] at l
      change 4*W v ≤ 2^d*12 at l
      omega
    intro y
    have := common p i all g
    exact MintFour.bound m w (by omega)
  have := t 0;have := t 1;have := t 2
  rw [Nat.pow_succ]
  unfold sum3 at s
  omega

private def omitTriple (i j k : Fin 3) : Box 3 :=
  (Side.omitOne i,Side.omitOne j,Side.omitOne k,())

def permutations : List (Box 3) :=
  [omitTriple 0 1 2, omitTriple 0 2 1, omitTriple 1 0 2, omitTriple 1 2 0, omitTriple 2 0 1, omitTriple 2 1 0]

theorem sharp :
    (∀ t, tally permutations t % 2 = 0) ∧
    (∀ b ∈ permutations, ∃ v, axis b 0 = .omitOne v) ∧
    (∀ v, (hue permutations 0 v).length=2) ∧
    4*CometCore.weight permutations = 21*2^3 := by
  refine ⟨?_,?_,?_,?_⟩
  · have y : ∀ a b c : Fin 3, tally permutations (a,b,c,()) % 2 = 0 := by decide +kernel
    rintro ⟨a,b,c,⟨⟩⟩
    exact y a b c
  · simp only [permutations,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel
  · decide +kernel
  · decide +kernel

end Ternary.MintSix
