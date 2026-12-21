import Ternary.VaultTightShadow
import Ternary.VaultTightMoment
import Ternary.VaultTightPair
namespace Ternary.Active.Refine.Foot.Offset.VaultT
open FoldT Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

private theorem even {Z P r S n : Nat} (t : Z=10*n) (u : 6*P=5*Z+r+3*S) :
    (r+S)%2=0 := by omega

private theorem rounds {Z P n : Nat} (t : Z=10*n) :
    (6*P=5*Z+2 → Z≤259 → Z≤240) ∧
    (6*P=5*Z+2 → Z<170 → Z≤140) ∧
    (6*P=5*Z → Z≤258 → Z≤240) ∧
    (6*P=5*Z → Z<170 → Z≤150) ∧
    (6*P=5*Z+4 → Z≤308 → Z≤280) ∧
    (6*P=5*Z+2 → Z≤311 → Z≤290) ∧
    (Z≤269 → Z≤260) ∧ (Z≤304 → Z≤300) := by
  subst Z
  repeat' constructor
  all_goals omega

theorem rates {Z E P J S B G q M U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (t : 24*S + 12*J + E ≤ 10*q)
    (short : E<20 → J=0 → 38*Z+440 ≤ 9720+55*E)
    (mix : 10*Z+8*J+6*S ≤ 12*P)
    (base : q + 5*Z=6*P+6*G+B)
    (tenth : J=0 → 4≤Z → 12*P≤10*Z+6*S+6 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<170)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (count : 10*M ≤ E)
    (nogap : J=0 → B=0 → E<20 → S=1 → 50*Z+40 < 60*P)
    (bonus : J=0 → M≤2 → 90*S+20*B+120*G ≤ 20*q+10*M) :
    4*Z + 720*S + 153*G ≤ 310*q + 290*B := by
  let r := q - (3*S+B+6*G)
  have eq : q = r + 3*S + B + 6*G := by unfold r;omega
  have four : 4*J ≤ r := by unfold r;omega
  by_cases high : 5832 ≤ 1420*r + 972*S + 2870*B + 7755*G + 36*J
  · omega
  have g : G=0 := by omega
  have ans : 4*Z ≤ 310*r + 210*S + 600*B → 4*Z + 720*S + 153*G ≤ 310*q + 290*B := by omega
  apply ans
  have res : 6*P=5*Z+r+3*S := by omega
  have cap : E+12*J≤10*r+6*S+10*B := by omega
  have back : J=0 → M≤2 → 30*S≤20*r+10*M := by
    intro a b;have := bonus a b;omega
  clear ans bonus t mix base
  by_cases little : Z < 4
  · have : 0<r+S+B := by omega
    omega
  by_cases large : 4 ≤ r
  · have b : B=0 := by omega
    have e : S=0 := by omega
    have y : r=4 := by omega
    by_cases j : J=0
    · have := tight j b;omega
    have : J=1 := by omega
    have : Z ≤ 315 := by omega
    have : 6*P=5*Z+4 := by omega
    omega
  have j : J=0 := by omega
  obtain ⟨n,ten⟩ := tenth j (by omega) (by omega)
  have par := even ten res
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8⟩ := rounds (P:=P) ten
  clear ten tenth
  by_cases b : B=0
  · have t0 := tight j b
    by_cases z : r=0
    · have := back j (by omega);omega
    by_cases z : r=1
    · have := back j (by omega)
      have e : S=1 := by omega
      have := nogap j b (by omega) e;omega
    by_cases z : r=2
    · by_cases e : S=0
      · have v := d1 (by omega) (by omega)
        have u := small j (Or.inl b) v (by omega)
        have := d2 (by omega) u
        omega
      have e : S=2 := by omega
      have := d7 (by omega)
      omega
    have : r=3 ∧ S=1 := by omega
    omega
  by_cases y : B=2
  · have : r=0 ∧ S=0 := by omega
    have := d8 (by omega)
    omega
  have y : B=1 := by omega
  by_cases e : r=0
  · have := back j (by omega)
    have ss : S=0 := by omega
    have := short (by omega) j
    have v := d3 (by omega) (by omega)
    have u := small j (Or.inr ⟨by omega,by omega⟩) v (by omega)
    have := d4 (by omega) u
    omega
  by_cases e : r=1
  · have : S=1 := by omega
    have := d5 (by omega) (by omega)
    omega
  have : r=2 ∧ S=0 := by omega
  have := d6 (by omega) (by omega)
  omega

end Ternary.Active.Refine.Foot.Offset.VaultT
