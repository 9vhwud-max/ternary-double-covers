import Ternary.UplandReturn

namespace Ternary.Upland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Active Active.Refine
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {x : Window d} {i : Fin d} {P Q : Window d → Prop}

/-! A charge on lines with a unique private position. -/

section
def Jam (L : List (Box d)) (i : Fin d) (P : Window d → Prop) (x : Window d) :=
  P x ∧ count L x=0 ∧ allAt i (mark P) x≤1

theorem line_entry (f : Window d → Nat) (v : Window d) (i : Fin d) (u : Cut) :
    f (put v i u) ≤ allAt i f v := by
  simp only [allAt,sum4,sum3]
  cases u with
  | none => omega
  | some a =>
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

theorem line_count (h : Double L) (hon : ∀ v, P v → field L i v % 2 = 1)
    (x : Window d) :
    allAt i (mark P) x ≤ allAt i (fun v => mark P v*count L v) x +
      allAt i (mark (Jam L i P)) x := by
  classical
  by_cases he : ∃ u, P (put x i u) ∧ count L (put x i u)=0
  · obtain ⟨u,hu,hz⟩ := he
    by_cases ht : allAt i (mark P) x≤1
    · have hb : Jam L i P (put x i u) := ⟨hu,hz,by
        simpa only [allAt,sum4,sum3,put_twice] using ht⟩
      have hh := line_entry (mark (Jam L i P)) x i u
      rw [show mark (Jam L i P) (put x i u)=1 by simp [mark,hb]] at hh
      omega
    have hg := hon _ hu
    rw [field_self] at hg
    have hh := odd_unique h i x hg
    have hj (v : Window d) :
        2*mark P v ≤ mark P v*count L v + 2*emptyAt L v := by
      have hc : count L v % 4 + 2*carry L v=2 := carry_formula h v
      unfold mark emptyAt
      split <;> split <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.mul_one,Nat.mul_zero] <;> omega
    have := hj (put x i none)
    have := hj (put x i (some 0))
    have := hj (put x i (some 1))
    have := hj (put x i (some 2))
    simp only [allAt,sum4,sum3] at *
    omega
  have ht (u : Cut) :
      mark P (put x i u) ≤ mark P (put x i u)*count L (put x i u) := by
    by_cases hu : P (put x i u)
    · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun hz => he ⟨u,hu,hz⟩)
    simp [mark,hu]
  have := ht none
  have := ht (some 0)
  have := ht (some 1)
  have := ht (some 2)
  simp only [allAt,sum4,sum3] at *
  omega

theorem jam_count (h : Double L) (hon : ∀ v, P v → field L i v % 2 = 1) :
    cells P ≤ bill L P + cells (Jam L i P) := by
  have ht := census_mono 1 1 (line_count h hon)
  rw [census_add,average,average,average] at ht
  unfold cells bill subtotal
  omega
end

/-! Every direction has at least the entire deficit in blocked holes. -/

section
def rivals (A : Fin d → Prop) (i j : Fin d) := A j ∧ j ≠ i
def alone (L : List (Box d)) (A : Fin d → Prop) (P : Window d → Prop) (i : Fin d) :=
  privatePart L P (rivals A i)
def blocked (L : List (Box d)) (A : Fin d → Prop) (P : Window d → Prop) (i : Fin d) :=
  Jam L i (alone L A P i)

theorem sole (s : Critical L A P) (v : Window d) (hv : alone L A P i v) :
    field L i v % 2=1 := by
  obtain ⟨j,hj,hg⟩ := s.lit _ hv.1
  by_cases he : j=i
  · exact he ▸ hg
  exact (hv.2 ⟨j,⟨hj,he⟩,hg⟩).elim

theorem each_axis (h : Double L) (s : Critical L A P) (hi : A i) :
    cells P ≤ bill L P + cells (blocked L A P i) := by
  have hs := reserve s (B:=rivals A i) ⟨fun _ he => he.1,i,hi,fun t => t.2 rfl⟩
  have ht := jam_count h (sole s (i:=i))
  unfold blocked alone at *
  omega

theorem find_block (h : Double L) (s : Critical L A P) (hi : A i) :
    ∃ v, blocked L A P i v := by
  classical
  apply Classical.byContradiction
  intro no
  have ht := each_axis h s hi
  have he : mark (blocked L A P i) = fun _ => 0 := by
    funext v
    simp [mark,show ¬blocked L A P i v from fun t => no ⟨v,t⟩]
  unfold cells at ht
  rw [he,census_const] at ht
  have hs := s.shortfall
  unfold cells at hs
  omega

theorem distinct_entries (f : Window d → Nat) (v : Window d) (i : Fin d)
    {u t : Cut} (hne : u ≠ t) :
    f (put v i u) + f (put v i t) ≤ allAt i f v := by
  let splitCut (z : Cut) : z=none ∨ z=some 0 ∨ z=some 1 ∨ z=some 2 := by
    cases z with
    | none => simp
    | some a =>
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> simp
  simp only [allAt,sum4,sum3]
  rcases splitCut u with rfl|rfl|rfl|rfl <;>
    rcases splitCut t with rfl|rfl|rfl|rfl <;> first | contradiction | omega

theorem three_exits (s : Critical L A P) (hi : A i) (hb : blocked L A P i x)
    {u : Cut} (hu : u ≠ axis x i) :
    P (put x i u) ∧ Lit L (rivals A i) (put x i u) := by
  classical
  have hp : P (put x i u) := s.links i hi x (sole s x hb.1) u hb.1.1
  refine ⟨hp,?_⟩
  apply Classical.byContradiction
  intro hn
  let Q := alone L A P i
  have ht := distinct_entries (mark Q) x i hu
  have h1 : Q (put x i u) := ⟨hp,hn⟩
  have h2 : Q x := hb.1
  rw [put_back,show mark Q x = 1 by simp [mark,h2],
    show mark Q (put x i u)=1 by simp [mark,h1]] at ht
  have he : allAt i (mark Q) x≤1 := hb.2.2
  omega
end

end Ternary.Upland
