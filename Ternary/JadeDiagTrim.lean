import Ternary.JadeDiag

/-! Deletions and simultaneous optimal same-tail replacements on all
27 graphs of maps of the alphabet. -/
namespace Ternary.JadeDiag
open Lower Chart DawnMix
open scoped Classical
set_option maxHeartbeats 2800000
variable {d : Nat} {A M : List (Box (d+2))} {R : List (Box d)}

def mark (f : I → I) (b : Box (d+2)) := active (tri fun i => covers b (graph f i))
def kept (L : List (Box (d+2))) (f : I → I) := total L (mark f)
def deleted (L : List (Box (d+2))) (f : I → I) := total L (fun b => 1-mark f b)

theorem accounting (L : List (Box (d+2))) (f : I → I) :
    kept L f + deleted L f = L.length := by
  unfold kept deleted
  rw [←total_plus,←Nat.one_mul L.length,←total_const]
  apply congrArg (total L);funext b
  unfold mark active;split <;> omega

noncomputable def keptAt (L : List (Box (d+2))) (t : Box d) (f : I → I) :=
  total L (fun b => if rest b = t then mark f b else 0)

private theorem sideBound (u : Side) (i : I) : u.hit i ≤ 1 := by
  cases u with
  | one a | omitOne a => revert i a;decide

private theorem prev (f : I → I) (b : Box (d+2)) :
    (∀ i, covers b (graph f i) ≤ mark f b) ∧
    tri (fun i => covers b (graph f i)) ≤ 2 * mark f b := by
  have z (i : I) : covers b (graph f i) ≤ b.1.hit i := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ (sideBound b.2.1 (f i))) (Nat.le_of_eq (Nat.mul_one _))
  have e : size b.1 ≤ 2 := by cases b.1 with
    | one a | omitOne a => revert a;decide
  have := z 0;have := z 1;have := z 2
  unfold size tri at e
  simp only [mark,active,tri]
  constructor
  · intro i
    have ii : ∀ i : I, i=0 ∨ i=1 ∨ i=2 := by decide
    have := sideBound b.1 i
    have := z i
    rcases (ii i) with rfl|rfl|rfl <;>
      by_cases q : covers b (graph f 0) + covers b (graph f 1) + covers b (graph f 2) = 0 <;>
      simp only [q,ite_true,ite_false] <;> omega
  by_cases q : covers b (graph f 0) + covers b (graph f 1) + covers b (graph f 2) = 0 <;>
    simp only [q,ite_true,ite_false] <;> omega

private theorem cellCost (L : List (Box (d+2))) (t : Box d) (f : I → I) :
    (∀ i, cell L t (graph f i) ≤ keptAt L t f) ∧
    tri (fun i => cell L t (graph f i)) ≤ 2 * keptAt L t f := by
  induction L with
  | nil => simp [cell,keptAt,tri]
  | cons b L ih =>
    obtain ⟨g,h⟩ := prev f b
    simp only [cell,keptAt,tri,total_cons] at *
    by_cases e : rest b = t
    · simp only [ite_eq_left e]
      exact ⟨fun i => Nat.add_le_add (g i) (ih.1 i),by omega⟩
    simp [e,ih.1,ih.2]

private theorem cheap (g : I → Nat) (small : ∀ i, g i ≤ 2) (u v : I → Nat)
    (a m : Nat) (p : ∀ i, g i = u i + 2*v i)
    (h : (∀ i, u i ≤ a) ∧ tri u ≤ 2*a) (k : (∀ i, v i ≤ m) ∧ tri v ≤ 2*m) :
    cost g ≤ a+m := by
  have := costRule g small
  have := h.1 0;have := h.1 1;have := h.1 2
  have := k.1 0;have := k.1 1;have := k.1 2
  have := p 0;have := p 1;have := p 2
  unfold tri at h k
  by_cases u : 2 ≤ a+m
  · omega
  have e (x y z : Nat) :
      (x+y+z ≤ 2 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1) →
      active x + active y + active z ≤ 1 + repeats x y z := by
    unfold active repeats;split <;> split <;> split <;> split <;> omega
  have o (x y z : Nat) :
      (x+y+z ≤ 2 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1) →
      active (2*x) + active (2*y) + active (2*z) ≤ 1 + repeats (2*x) (2*y) (2*z) := by
    unfold active repeats;split <;> split <;> split <;> split <;> omega
  rcases (show a=0 ∧ m=0 ∨ a=1 ∧ m=0 ∨ a=0 ∧ m=1 by omega) with ⟨ha,hm⟩|⟨ha,hm⟩|⟨ha,hm⟩
  · have z (i) : g i = 0 := by have := p i;have := h.1 i;have := k.1 i;omega
    simp [cost,splitSide,z,pieces]
  · have := e (g 0) (g 1) (g 2) (by omega);omega
  · have := o (v 0) (v 1) (v 2) (by omega)
    have e (i) : g i = 2*v i := by have := p i;have := h.1 i;omega
    have l := (costRule g small).1
    simp only [e] at l
    omega

theorem packet (h : Mixed A M) (p : Represents A M R) (f : I → I) (t : Box d) (m : t ∈ R) :
    cost (profile A M (graph f) t) ≤ keptAt A t f + keptAt M t f := by
  exact cheap _ (fun i => small h p t m _) (fun i => cell A t (graph f i))
    (fun i => cell M t (graph f i)) _ _ (fun _ => rfl) (cellCost A t f) (cellCost M t f)

end Ternary.JadeDiag
