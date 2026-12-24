import Ternary.HazelLoose

/-! Two-point quadratic stability including the refund on the new triples. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem isolated_refund (h : Double L) (a : C L 0 = 0) (b : C L 1 = 3)
    (c : Xi L i = 3) (e : ∀ j, Xij L i j = 0) :
    6*(3*(d-1)-C L 2)^2 ≤ 6*C L 3 + sumT (extra L) := by
  obtain ⟨j,u,t⟩ := star h a b
  have p : i=j := by
    by_cases r : i=j
    · exact r
    · have := t i r; omega
  subst j
  obtain ⟨o,H⟩ := getHub h a b c t
  have z := leaves_square H (free_eq e)
  unfold residual at z
  have := gap_budget H; omega

theorem shifted_square (h : Double L) (a : C L 0 = 2) (b : C L 1 = 0) :
    2*d ≤ C L 2 ∧ 5*(3*d - C L 2)^2 ≤ 6*C L 3 + 5*C L 2 := by
  have r := sparse h (m:=2) (by decide) (by omega)
  have := Myrtle.partition L
  have := axis_upper L
  refine ⟨by omega,?_⟩
  obtain ⟨x,R,hx,r3,H,z,e,s,p,ranks⟩ := suspension h a b
  have q := isolated_refund H z e s p
  rw [ranks 2 (by decide),ranks 1 (by decide),b,Nat.add_zero (C L 2)] at q
  have r := old_cost R hx
  rw [r3] at r
  rw [Nat.add_sub_cancel,show (2:Nat)+1=3 by rfl] at q
  omega

end Ternary.Hazel
