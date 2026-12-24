import Ternary.KestrelImpossible
import Ternary.KestrelASide

/-! Six arbitrary minima, rather than five on two specified axes, already force size 81. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

/-- No six-cube of size at most eighty has two 41-sections on each of
three axes. The transverse labels, including their orientation, are inferred. -/
theorem exclude_triple (h : Double L) (st : s≠t) (sj : s≠j) (tj : t≠j)
    (a : 2≤many L s) (b : 2≤many L t) (c : 2≤many L j) :
    81 ≤ L.length := by
  by_cases x : 5≤many L s+many L t
  · exact two_axes h st x
  by_cases y : 5≤many L s+many L j
  · exact two_axes h sj y
  obtain ⟨o,q,i,k,p⟩ := choose_block h st sj tj (by omega) (by omega) (by omega)
  cases q
  · exact A_exclude p
  exact J_exclude p

/-- The six remaining plane minima in Willow cannot coexist. -/
theorem six_marks (h : Double L) (z : 6≤sumI (many L)) : 81≤L.length := by
  by_cases n : L.length ≤ 80
  · obtain ⟨s,t,j,st,sj,tj,a,b,c,_⟩ := (tripod h n).2 z
    exact exclude_triple h st sj tj (by omega) (by omega) (by omega)
  omega

theorem mark_five (h : Double L) (n : L.length≤80) : sumI (many L)≤5 := by
  by_cases e : 6≤sumI (many L)
  · have := six_marks h e; omega
  omega

theorem floor751 (h : Double L) (m : L.length ≤ 80) :
    751 ≤ total L (fun x => 6+pairs x) ∧ (L.length=78 → 283 ≤ total L pairs) := by
  have r := sumI_mono (count_cost h)
  have g : sumI (fun _ : I => 126) = 756 := by rfl
  rw [g,sumI_add,total_depth] at r
  have := mark_five h m
  refine ⟨by omega,fun e => ?_⟩
  rw [total_plus,total_const] at r
  omega

theorem sharp_threshold :
    (∀ A : List (Box 6), Double A → 6 ≤ sumI (many A) → 81 ≤ A.length) ∧
    ∃ A : List (Box 6), Double A ∧ A.length=81 ∧ 6 ≤ sumI (many A) := by
  refine ⟨fun _ h => six_marks h,example81,example_exact,example_full.1,?_⟩
  have f (i : I) (p : Full example81 i) : many example81 i=3 := by
    have a := p 0; have b := p 1; have c := p 2
    unfold Violet.Minimum at a b c
    simp [many,a,b,c]
  have e := f 3 example_full.2.1
  have g := f 4 example_full.2.2.1
  have l (i : I) :
      3*(if i=3 then 1 else 0)+3*(if i=4 then 1 else 0) ≤ many example81 i := by
    by_cases d : i=3
    · subst i; rw [e]; decide
    by_cases v : i=4
    · subst i; rw [g]; decide
    simp [d,v]
  have d := sumI_mono l
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta] at d
  exact d

end Ternary.Kestrel
