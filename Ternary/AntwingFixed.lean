import Ternary.SkyrunnerMiddle

/-! The exceptional hit next to a corner is a point box. -/
namespace Ternary.Antwing
open Cycle Lift
set_option maxHeartbeats 6760000
set_option maxRecDepth 6766

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

theorem forced (p : inc b x=1) (a : Hue) :
    x.count a + pairs b a ≤ ones b a + rank b := by
  induction b generalizing x with
  | nil => cases x <;> simp [inc,rank,tri,pairs,ones] at *
  | cons s b ih =>
    cases x with
    | nil => cases p
    | cons i x =>
      obtain ⟨h,k⟩ := split_inc p
      have q := ih k
      cases s with
      | one j =>
        rw [add_one]
        simp [Side.hit] at h
        subst i
        unfold pairs ones at *
        by_cases e : j=a <;> simp [e] <;> omega
      | omitOne j =>
        rw [add_pair]
        simp [Side.hit] at h
        unfold pairs ones at *
        by_cases e : i=a
        · subst i
          simp [Ne.symm h]
          omega
        by_cases g : j=a <;> simp [e,g] <;> omega

theorem fixed_near (m : 6≤x.length) {a : Hue} (u : x.length ≤ x.count a + 1)
    (p : inc b x=1) (n : ¬Canonical b) (r : Narrow b) : rank b=0 := by
  have q := many p r.1 a
  have j : ∀ i, 0 < pairs b i → i=a := by
    intro i k
    by_cases f : i=a
    · exact f
    have z := r.2 _ k a (Ne.symm f)
    omega
  have e : rank b = pairs b a := by
    have other (i : Hue) (v : i≠a) : pairs b i=0 := by
      by_cases k : 0<pairs b i
      · exact (v (j i k)).elim
      omega
    unfold rank tri
    rcases hues a with rfl|rfl|rfl
    · rw [other 1 (by decide),other 2 (by decide)] <;> omega
    · rw [other 0 (by decide),other 2 (by decide)] <;> omega
    · rw [other 0 (by decide),other 1 (by decide)] <;> omega
  have k := forced p a
  have y := census b
  have z := dims p
  by_cases t : rank b=0
  · exact t
  apply (n (by_ones r (by omega) a ?_)).elim
  intro i h
  unfold tri at y
  rcases hues a with rfl|rfl|rfl <;> rcases hues i with rfl|rfl|rfl <;> first | rfl | omega

end Ternary.Antwing
