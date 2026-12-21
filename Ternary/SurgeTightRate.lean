import Ternary.SurgeTightFull
import Ternary.SurgeTightEdge
import Ternary.SurgeTightSingle
import Ternary.SurgeTightShadow
import Ternary.SurgeTightRows
namespace Ternary.Active.Refine.Foot.Offset.SurgeT

private theorem roundTen {Z P n : Nat} (t : Z=10*n) :
    (6*P=5*Z+2 → Z≤259 → Z≤240) ∧
    (6*P=5*Z → Z≤258 → Z≤240) ∧
    (6*P=5*Z+2 → Z≤277 → Z≠260 → Z≤230) ∧
    (6*P=5*Z+8 → Z≤269 → Z≠260 → Z≤230) ∧
    (6*P=5*Z+6 → Z≤269 → Z≤240) := by
  subst Z
  repeat' constructor
  all_goals omega

private theorem roundSix {Z P : Nat} (e : 6*P=5*Z+4)
    (b : Z≤265) (x : Z≠262) : Z≤256 := by omega

private theorem parity {Z P r S n : Nat} (t : Z=10*n) (u : 6*P=5*Z+r+3*S) :
    (r+S)%2=0 := by omega

theorem rates {Z E P J S B G q U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (t : 24*S + 12*J + E ≤ 10*q)
    (nosolo : 10*Z+8*J+6*S=12*P → J ≠ 1)
    (clean : 10*Z+8*J=12*P → J=0 → E≤29 → Z≤255)
    (rows : J=0 → 12*P≤10*Z+6*S+4 → 4*Z≤1080+E)
    (skip : J=0 → E<40 → 12*P≤10*Z+6*S+4 → Z≠260)
    (edge : J=0 → 12*P≤10*Z+8 → Z≠262)
    (noSingle : J=0 → 3≤Z → 12*P≤10*Z+6*S+2 → S=0)
    (short : E<20 → J=0 → 38*Z+440 ≤ 9720+55*E)
    (mix : 10*Z+8*J+6*S ≤ 12*P)
    (base : q + 5*Z=6*P+6*G+B)
    (tenth : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<120)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E) :
    8*Z + 1152*S + 255*G ≤ 518*q + 442*B := by
  let r := q - (3*S+B+6*G)
  have eq : q = r + 3*S + B + 6*G := by unfold r;omega
  have four : 4*J ≤ r := by unfold r;omega
  by_cases high : 11664 ≤ 2330*r + 1854*S + 4540*B + 12705*G + 72*J
  · omega
  have g : G=0 := by omega
  have ans : 8*Z ≤ 518*r + 402*S + 960*B → 8*Z + 1152*S + 255*G ≤ 518*q + 442*B := by omega
  apply ans
  have res : 6*P=5*Z+r+3*S := by omega
  have cap : E+12*J≤10*r+6*S+10*B := by omega
  clear ans t mix base
  by_cases little : Z < 4
  · have : 0<r+S+B := by omega
    omega
  have j : J=0 := by
    by_cases p : J=0
    · exact p
    exact False.elim (nosolo (by omega) (by omega))
  by_cases large : 4 ≤ r
  · have b : B=0 := by omega
    have t0 := tight j b
    by_cases z : r=4 ∧ S=0
    · have : Z≤265 := by omega
      have := roundSix (P:=P) (by omega) this (edge j (by omega))
      omega
    omega
  obtain ⟨n,ten⟩ := tenth j (by omega) (by omega)
  have par := parity ten res
  obtain ⟨d1,d2,d3,d4,d5⟩ := roundTen (P:=P) ten
  clear ten tenth
  by_cases low : r≤1
  · have ss := noSingle j (by omega) (by omega)
    have z : r=0 := by omega
    by_cases p : B=2
    · have := clean (by omega) j (by omega)
      have := d2 (by omega) (by omega)
      omega
    have y : B=1 := by omega
    have := short (by omega) j
    have v := d2 (by omega) (by omega)
    have := small j (Or.inr ⟨by omega,ss⟩) v (by omega)
    omega
  by_cases p : r=3
  · have b : B=0 := by omega
    have o : S=1 := by omega
    have := tight j b
    have := d5 (by omega) (by omega)
    omega
  have z : r=2 := by omega
  have sk := skip j (by omega) (by omega)
  by_cases b : B=0
  · have := tight j b
    by_cases e : S=0
    · have v := d1 (by omega) (by omega)
      have := small j (Or.inl b) v (by omega)
      omega
    have o : S=2 := by omega
    have := d4 (by omega) (by omega) sk
    omega
  have : B=1 ∧ S=0 := by omega
  have := rows j (by omega)
  have := d3 (by omega) (by omega) sk
  omega

end Ternary.Active.Refine.Foot.Offset.SurgeT
