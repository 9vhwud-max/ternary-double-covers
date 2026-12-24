import Ternary.IbisFund

/-! Local ballot costs, normalized over the three distinct projections of a support. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

def bill (V : Array3 d) (i j k : Fin d) := charge (V i j k) (V j i k) (V i k j)

theorem bill12 {V : Array3 d} (r : ∀ i j k, V i j k = V k j i) (i j k : Fin d) :
    bill V i j k = bill V j i k := by
  unfold bill charge
  rw [r i k j]; omega

theorem bill23 {V : Array3 d} (r : ∀ i j k, V i j k = V k j i) (i j k : Fin d) :
    bill V i j k = bill V i k j := by
  unfold bill charge
  rw [r j i k]; omega

noncomputable def both (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (f : Fin d → Fin d) (i j k : Fin d) :=
  bill (vote L s o f true) i j k + bill (vote L s o f false) i j k

theorem both12 (M : Matching L s f) (o : Fin d → Z) (i j k : Fin d) :
    both L s o f i j k = both L s o f j i k := by
  unfold both
  rw [bill12 (vote_rev M o true) i j k,bill12 (vote_rev M o false) i j k]

theorem both23 (M : Matching L s f) (o : Fin d → Z) (i j k : Fin d) :
    both L s o f i j k = both L s o f i k j := by
  unfold both
  rw [bill23 (vote_rev M o true) i j k,bill23 (vote_rev M o false) i j k]

theorem loose_bill (U : Loose L i j k) (H : Hub L s o) (f : Fin d → Fin d) (a : Bool) :
    bill (vote L s o f a) i j k ≤ 3*size3 L i j k := by
  have t : i ≠ j ∧ i ≠ k ∧ j ≠ k := ⟨U.ij,U.ik,U.jk⟩
  unfold bill size3
  rw [ite_eq_left t,vote_loose U,vote_loose U.swap,vote_loose U.turn,
    U.ticket_eq,U.swap.ticket_eq,U.turn.ticket_eq]
  have h1 := U.three H
  have h2 := U.swap.three H
  have h3 := U.turn.three H
  have h4 := U.four H
  have h5 := U.rev.four H
  have h6 := U.turn.four H
  have h7 := U.five H
  rw [c12 L j i k] at h2
  rw [c23 L i k j] at h3 h6
  rw [show Sora.count L k j i = Sora.count L i j k by unfold Sora.count; rw [cube13]] at h5
  by_cases x : Sora.Active L i j k
  · rw [ite_eq_left x]
    by_cases y : Sora.Active L j i k
    · rw [ite_eq_left y]
      split
      · next z => have := h7 x y z; unfold charge; omega
      · have := h4 x y; unfold charge; omega
    rw [ite_eq_right y]
    split
    · next z => have := h5 x.rev z.rev; unfold charge; omega
    · have := h1 x; unfold charge; omega
  rw [ite_eq_right x]
  by_cases y : Sora.Active L j i k
  · rw [ite_eq_left y]
    split
    · next z => have := h6 z y.rev; unfold charge; omega
    · have := h2 y; unfold charge; omega
  rw [ite_eq_right y]
  split
  · next z => have := h3 z; unfold charge; omega
  · unfold charge; omega

end Ternary.Ibis
