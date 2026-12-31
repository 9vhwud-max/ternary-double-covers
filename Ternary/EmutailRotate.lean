import Ternary.EmutailThree

/-! A rotation of three positions in an invariant cover. -/
namespace Ternary.Emutail
open Cycle Lift
set_option maxHeartbeats 6600000
set_option maxRecDepth 6606

open Rustywing Amberwing Greenbrow Nightbird
variable {d : Nat} {L : List Tile} {b : Tile}

theorem cycle3 (a b c : Side) (u : Tile) :
    (a::b::c::u).Perm (b::c::a::u) := by
  exact (List.Perm.swap b a _).trans ((List.Perm.swap c a _).cons b)

theorem collision (h : Exact d L) (s : Symmetric L)
    {a b c : Side} {u : Tile} (k : a::b::c::u ∈ L)
    {i : Hue} (p : a.hit i=1) (q : b.hit i=1) (r : c.hit i=1) : a=b := by
  apply Classical.byContradiction
  intro ne
  have j := by_hist s k (cycle3 a b c u)
  have l := by_hist s j (cycle3 b c a u)
  obtain ⟨x,m,n⟩ := inhabit u
  let y : Pt := i::i::i::x
  have f : y.length=d := by
    have z := h.1 _ k
    simp only [y,List.length_cons,m] at *
    exact z
  have v : 3 ≤ sumAt L y := by
    apply three (i:=k) (j:=j) (k:=l)
    · simp [ne]
    · simp [Ne.symm ne]
    · simp [ne]
    all_goals simp [y,inc,p,q,r,n]
  rw [h.2 y f] at v
  omega

end Ternary.Emutail
