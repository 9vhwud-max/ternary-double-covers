import Ternary.RosetailOverlap

/-! A classification for invariant double covers in dimension at least five. -/
namespace Ternary.Rosetail
open Cycle Lift
set_option maxHeartbeats 6610000
set_option maxRecDepth 6616

open Rustywing Amberwing Greenbrow Nightbird Emutail
variable {d : Nat} {L : List Tile} {b : Tile}

/-- At most two non-matching singleton sides can accompany one pair. -/
def Narrow (b : Tile) := rank b ≤ 1 ∧
  ∀ a, 0 < pairs b a → ∀ i, i≠a → ones b i ≤ 1

def Shape (b : Tile) := Canonical b ∨ Narrow b

theorem simple (v : Shape b) : Simple b :=
  v.imp_right And.left

theorem singleton_cap (h : Exact d L) (s : Symmetric L) (k : b∈L)
    {a : Hue} (w : 0 < pairs b a) (i : Hue) (f : i≠a) : ones b i ≤ 1 := by
  by_cases p : 0 < ones b i
  · exact (one_pair h s k p w f).1
  omega

theorem small_rank (h : Exact d L) (s : Symmetric L) (k : b∈L)
    (n : ¬Canonical b) (i : Hue) : pairs b i ≤ 1 := by
  by_cases v : 2 ≤ pairs b i
  · exact (n (repeated h s k v)).elim
  omega

theorem shape (t : 5 ≤ d) (h : Exact d L) (s : Symmetric L)
    (k : b∈L) : Shape b := by
  by_cases m : Canonical b
  · exact Or.inl m
  apply Or.inr
  refine ⟨?_,fun _ w => singleton_cap h s k w⟩
  have x := census b
  rw [h.1 b k] at x
  have p := small_rank h s k m 0
  have q := small_rank h s k m 1
  have r := small_rank h s k m 2
  have z0 (w : 0 < pairs b 0) := And.intro
    (singleton_cap h s k w 1 (by decide)) (singleton_cap h s k w 2 (by decide))
  have z1 (w : 0 < pairs b 1) := And.intro
    (singleton_cap h s k w 0 (by decide)) (singleton_cap h s k w 2 (by decide))
  have z2 (w : 0 < pairs b 2) := And.intro
    (singleton_cap h s k w 0 (by decide)) (singleton_cap h s k w 1 (by decide))
  have m0 (v : 0 < pairs b 1) (w : 0 < pairs b 2) :=
    absent h s k v w (by decide) (i:=0) (by decide) (by decide)
  have m1 (v : 0 < pairs b 0) (w : 0 < pairs b 2) :=
    absent h s k v w (by decide) (i:=1) (by decide) (by decide)
  have m2 (v : 0 < pairs b 0) (w : 0 < pairs b 1) :=
    absent h s k v w (by decide) (i:=2) (by decide) (by decide)
  unfold rank tri at x ⊢
  by_cases h0 : 0 < pairs b 0
  · obtain ⟨a,b'⟩ := z0 h0
    by_cases h1 : 0 < pairs b 1
    · have v := z1 h1
      have j := m2 h0 h1
      by_cases h2 : 0 < pairs b 2
      · have u := m0 h1 h2
        omega
      omega
    by_cases h2 : 0 < pairs b 2
    · have v := z2 h2
      have j := m1 h0 h2
      omega
    omega
  by_cases h1 : 0 < pairs b 1
  · by_cases h2 : 0 < pairs b 2
    · have v := z1 h1
      have j := z2 h2
      have u := m0 h1 h2
      omega
    omega
  omega

end Ternary.Rosetail
