import Ternary.FoldTightBudget
namespace Ternary.Active.Refine.Foot.Offset.FoldT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem rates {Z E P J S B G q M U : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (t : 24*S + 12*J + E ≤ 10*q)
    (u : 240*S + 180*J + 300*G + 50*B ≤ 50*q + 7*E)
    (ge : G≠1)
    (short : E<20 → J=0 → 38*Z+440 ≤ 9720+55*E)
    (few : E<20 → 38*Z+152*J ≤ 9720+55*E)
    (base : q + 5*Z=6*P+6*G+B)
    (tenth : J=0 → 3≤Z → 12*P≤10*Z+6*S+4 → ∃ n, Z=10*n)
    (small : J=0 → B=0 ∨ E≤11 ∧ S=0 → Z≤240 → 6*P≤5*Z+2 → Z<200)
    (clean : S=0 → J=0 → B=0 → 12 ≤ E)
    (tight : J=0 → B=0 → 10*P + 13*U ≤ 1620 + 15*Z + 5*S)
    (waste : 7*Z ≤ 7*U + E)
    (count : 10*M ≤ E)
    (plain : 90*S+60*J+20*B+120*G ≤ 20*q+40*M)
    (bonus : J=0 → M≤2 → 90*S+20*B+120*G ≤ 20*q+10*M)
    (nogap : J=0 → B=0 → E<20 → S=1 → 50*Z+40 < 60*P) :
    Z + 216*S + 46*G ≤ 91*q + 89*B := by
  have a : 300*G+408*S+264*J+50*B ≤ 120*q := by omega
  by_cases hi : 12 ≤ q
  · omega
  by_cases tiny : q ≤ 2
  · have j : J=0 := by omega
    have s : S=0 := by omega
    have g : G=0 := by omega
    by_cases big : 3≤Z
    · obtain ⟨n,r⟩ := tenth j big (by omega)
      have e : q=1 ∧ B=1 ∨ q=2 ∧ B=0 ∨ q=2 ∧ B=2 := by
        have := clean s j
        have := bonus j (by omega)
        omega
      rcases e with ⟨one,b⟩|⟨two,b⟩|⟨two,b⟩
      · have := short (by omega) j
        have := small j (Or.inr ⟨by omega,s⟩) (by omega) (by omega)
        omega
      · have := tight j b
        have : Z ≤ U+2 := by omega
        have := small j (Or.inl b) (by omega) (by omega)
        omega
      omega
    omega
  clear small clean
  by_cases e3 : q=3
  · clear tenth short nogap bonus count plain
    have e : S=0 := by omega
    by_cases b : B=0
    · by_cases j : J=0
      · have := tight j b;omega
      have := few (by omega);omega
    omega
  clear few
  by_cases four : q=4
  · by_cases o : S=1
    · have j : J=0 := by omega
      have := short (by omega) j
      by_cases b : B=0
      · have := nogap j b (by omega) o;omega
      by_cases z : 3≤Z
      · obtain ⟨n,r⟩ := tenth j z (by omega)
        omega
      omega
    omega
  clear short nogap
  by_cases five : q=5
  · by_cases o : S=1
    · have j : J=0 := by omega
      by_cases b : B=0
      · have := tight j b
        by_cases z : 3≤Z
        · obtain ⟨n,r⟩ := tenth j z (by omega);omega
        omega
      omega
    omega
  clear tenth
  by_cases seven : q=7
  · by_cases e : S=2
    · have := bonus (by omega) (by omega);omega
    omega
  clear bonus
  by_cases eight : q=8
  · by_cases e : S=2
    · by_cases b : B=0
      · have := tight (by omega) b;omega
      omega
    omega
  by_cases two : S=2 <;> omega

end Ternary.Active.Refine.Foot.Offset.FoldT
