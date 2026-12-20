import Ternary.LineEnergy
import Ternary.ActiveRefine

/-! Weight the productive axes separately and use the second moment.
No cap on the number of vertices in a component is imposed here. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i : Fin d}

theorem live_at (h : Double L) {c : Window d} (z : count L c = 0) :
    ∃ i, serves L i c := by
  have ho : ∃ i, field L i c % 2 = 1 := by
    apply Classical.byContradiction
    intro no
    have hf : count L c % 4 + 2*carry L c = 2 := carry_formula h _
    rw [no_field c no,z] at hf; contradiction
  obtain ⟨i,hi⟩ := choose_first (rank L) c ho
  exact ⟨i,⟨hi.1,fun j hj => by have := hi.2 j hj; omega⟩,
    axis c i,by rw [put_back,z]⟩

variable (a : Fin d → Nat)
noncomputable def cost (L : List (Box d)) (c : Window d) :=
  sumI (fun i => a i * vote L c i)
noncomputable def rivals (L : List (Box d)) (i : Fin d) (c : Window d) :=
  sumI (fun j => a j * rival L i c j)
noncomputable def cross (L : List (Box d)) (c : Window d) :=
  sumI (fun i => (a i * vote L c i) * rivals a L i c)

noncomputable def prices (h : Double L) (ha : ∀ i, 0 < a i) : Prices L where
  fee i c := a i * vote L c i
  same i c u := by
    classical
    have he : serves L i (put c i u) ↔ serves L i c :=
      ⟨fun e => by simpa only [put_twice,put_back] using keep e (axis c i),fun e => keep e u⟩
    simp [vote,he]
  odd i c hn := by
    by_cases e : serves L i c
    · exact e.1.1
    simp [vote,e] at hn
  live c z := by
    obtain ⟨i,hi⟩ := live_at h z
    exact Nat.lt_of_lt_of_le (by simpa [vote,hi] using ha i)
      (sumI_ge (fun j => a j * vote L c j) i)

theorem line_price (c : Window d) (hi : serves L i c) (z : count L c = 0) :
    allAt i (cost a L) c ≤ 4*cost a L c + 2*rivals a L i c := by
  have e (j : Fin d) : allAt i (fun t => a j * vote L t j) c ≤
      4*(a j * vote L c j) + 2*(a j * rival L i c j) := by
    have hk := Nat.mul_le_mul_left (a j) (voice c hi z j)
    simp only [allAt,sum4,sum3,Nat.mul_add,Nat.mul_left_comm (a j) 4,
      Nat.mul_left_comm (a j) 2] at hk ⊢
    exact hk
  have := sumI_mono e
  rw [sumI_add,sumI_mul,sumI_mul] at this
  simpa only [allAt,sum4,sum3,sumI_add,cost,rivals] using this

theorem local_contact (h : Double L) (ha : ∀ i, 0 < a i) (c : Window d)
    (z : count L c = 0) :
    (prices a h ha).contacts c ≤ 4 * cost a L c ^ 2 + 2 * cross a L c := by
  have e (i : Fin d) :
      (a i * vote L c i) * allAt i (cost a L) c ≤
      (4*cost a L c) * (a i * vote L c i) + 2*((a i * vote L c i)*rivals a L i c) := by
    by_cases hi : serves L i c
    · have := Nat.mul_le_mul_left (a i * vote L c i) (line_price a c hi z)
      grind
    simp [vote,hi]
  have s := sumI_mono e
  rw [sumI_add,sumI_mul,sumI_mul] at s
  change _ ≤ (4*cost a L c)*cost a L c + 2*cross a L c at s
  rw [Nat.mul_assoc,← Nat.pow_two] at s
  exact s

/-- A local test averaging the rivals of *all* productive directions
through a hole; not a separate bound on the number at each one. -/
theorem weighted_threshold (h : Double L) (ha : ∀ i, 0 < a i)
    (hw : ∀ c, count L c = 0 → cross a L c ≤ 3 * cost a L c ^ 2) : 2^d ≤ L.length := by
  apply (prices a h ha).local_test h
  intro c z
  have := local_contact a h ha c z
  have := hw c z
  change _ ≤ 10 * cost a L c ^ 2
  omega

theorem axis_threshold (h : Double L) (ha : ∀ i, 0 < a i)
    (hw : ∀ c i, count L c = 0 → serves L i c → rivals a L i c ≤ 3*cost a L c) :
    2^d ≤ L.length := by
  apply weighted_threshold a h ha
  intro c z
  have e (i : Fin d) : (a i * vote L c i) * rivals a L i c ≤
      3*cost a L c * (a i * vote L c i) := by
    by_cases hi : serves L i c
    · rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (hw c i z hi)
    simp [vote,hi]
  have s := sumI_mono e
  rw [sumI_mul] at s
  change cross a L c ≤ 3 * cost a L c * cost a L c at s
  rw [Nat.mul_assoc,← Nat.pow_two] at s
  exact s

theorem excess (h : Double L) (small : L.length < 2^d) (ha : ∀ i, 0 < a i) :
    ∃ c, count L c = 0 ∧ 3 * cost a L c ^ 2 < cross a L c := by
  apply Classical.byContradiction
  intro no
  exact Nat.not_le_of_lt small (weighted_threshold a h ha
    (fun c z => Nat.le_of_not_lt fun e => no ⟨c,z,e⟩))

end Ternary.Active.Refine
