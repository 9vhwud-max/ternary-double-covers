import Ternary.SparseAxes
import Ternary.EightJoint

/-!
# A two-way restriction on singleton counts
A section containing just one one-pair occurrence in a specified
direction forces the reverse count to occupy two distinct letters.
The two traces here come from the same occurrences, not just lists
with compatible rank totals.
-/
namespace Ternary.Wren
open Lower Chart Joint
set_option maxHeartbeats 2600000

variable {d : Nat} {L : List (Box d)}

/-- Marginals for a cut through the empty support. -/
theorem empty_faces (L : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => C (restrictList L i v) 0) = C L 0 + 2*Xi L i := by
  simpa only [zero_eq, freq_zero, freq_one] using (together L i (zero d)).symm

theorem empty_even (h : Double L) : C L 0 % 2 = 0 := by
  rw [← freq_zero]
  exact Joint.even h

private theorem odd_pow (n : Nat) : 3^n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem low_parity (h : Double L) : (C L 0 + 2*C L 1) % 4 = 2 := by
  have := odd_pow d
  obtain ⟨m,hm⟩ := volume_low h
  omega

private theorem diagonal (L : List (Box d)) (i : Fin d) (v : Fin 3) :
    Y L i i v = 0 := by simp [Y, total_const]

private theorem single_cell (L : List (Box (d+2))) (i j : Fin (d+2)) (ne : i ≠ j)
    (k : Fin (d+1)) (hk : ∀ b : Box (d+2), axis (shrink b j) k = axis b i)
    (v w : Fin 3) :
    C (restrictList (restrictList L j w) k v) 0 ≤ C L 0 + Y L i j v + Y L j i w := by
  unfold C Y
  simp only [ne, Ne.symm ne, ite_false, restrict_total, ← total_plus]
  apply total_le
  intro x _
  rw [hk, pairs_shrink x j, pairs_shrink (shrink x j) k, hk]
  cases axis x i <;> cases axis x j <;> simp [isPair,Side.hit] <;> grind

private theorem survives (L : List (Box (d+2))) (i j : Fin (d+2)) (ne : i ≠ j)
    (k : Fin (d+1)) (hk : ∀ b : Box (d+2), axis (shrink b j) k = axis b i)
    (w : Fin 3) :
    Xi (restrictList L j w) k = Y L j i w := by
  unfold Y Xi
  rw [restrict_total]
  apply congrArg (total L)
  funext x
  simp only [Ne.symm ne,ite_false,hk,pairs_shrink x j]
  grind

/-- If the reverse projections vanish away from a single letter,
no forward projection can have a count of one. -/
theorem one_forces_two (h : Double L) (empty : C L 0 = 0)
    {i j : Fin d} (ne : i ≠ j) (u : Fin 3)
    (lock : ∀ v, v ≠ u → Y L i j v = 0) (w : Fin 3) :
    Y L j i w ≠ 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k,hk⟩ := keep j i (Ne.symm ne)
    cases d with
    | zero => exact Fin.elim0 k
    | succ n =>
      intro bad
      have eq := empty_faces (restrictList L j w) k
      rw [survives L i j ne k hk, bad, sum3] at eq
      have cap := one_cut (restrictList L j w) k u
      rw [survives L i j ne k hk, bad] at cap
      have vanish (v : Fin 3) (hu : v ≠ u) :
          C (restrictList (restrictList L j w) k v) 0 = 0 := by
        have le := single_cell L i j ne k hk v w
        rw [empty, lock v hu, bad] at le
        have := empty_even (restrict_double (restrict_double h j w) k v)
        omega
      have cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · have := vanish 1 (by decide)
        have := vanish 2 (by decide)
        omega
      · have := vanish 0 (by decide)
        have := vanish 2 (by decide)
        omega
      · have := vanish 0 (by decide)
        have := vanish 1 (by decide)
        omega

/-- An axis with two one-pair boxes has a letter with no point traces. -/
theorem missing_face {A : List (Box (d+1))} (h : Double A) (empty : C A 0 = 0)
    {i : Fin (d+1)} (tiny : Xi A i ≤ 2) :
    ∃ v, C (restrictList A i v) 0 = 0 := by
  have eq := empty_faces A i
  rw [empty,sum3] at eq
  have ev (v) := empty_even (restrict_double h i v)
  have := ev 0
  have := ev 1
  have := ev 2
  by_cases e : C (restrictList A i 0) 0 = 0
  · exact ⟨0,e⟩
  by_cases f : C (restrictList A i 1) 0 = 0
  · exact ⟨1,f⟩
  exact ⟨2,by omega⟩

/-- A low count on the first axis forces concentration on one letter.
Other axes need only be small in the relevant *row*. -/
theorem forced_lock (h : Double L) (empty : C L 0 = 0) {i j : Fin d}
    (ne : i ≠ j) (tiny : Xi L i ≤ 2) (three : Xi L j + 2*Xij L i j ≤ 3)
    (others : ∀ k, k ≠ i → k ≠ j → Xi L k + Xij L i k ≤ 2) :
    ∃ u, Y L i j u = 3 ∧ ∀ v, v ≠ u → Y L i j v = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨u,hu⟩ := missing_face h empty tiny
    have ho : sumI (fun k => Y L i k u) % 2 = 1 := by
      rw [sumY]
      have := low_parity (restrict_double h i u)
      omega
    obtain ⟨k,hk⟩ := find_odd _ ho
    have kn : i ≠ k := by
      intro e; subst k
      rw [diagonal] at hk; contradiction
    obtain ⟨l,hl⟩ := two_cut L i k kn u
    have hn := Xi_no_one (restrict_double h i u) hu l
    have eq : k = j := by
      by_cases e : k = j
      · exact e
      have := Y_cap L i k kn u
      have := others k (Ne.symm kn) e
      omega
    subst k
    have tot := Y_sum L i j ne
    unfold sum3 at tot
    have letters (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    refine ⟨u, ?_, ?_⟩
    · rcases letters u with rfl|rfl|rfl <;> omega
    · intro v e
      rcases letters u with rfl|rfl|rfl <;> rcases letters v with rfl|rfl|rfl <;> omega

end Ternary.Wren
