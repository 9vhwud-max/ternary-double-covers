import Ternary.SpanTable

namespace Ternary.Span
open Chart Lower
variable {α : Type} {D : List α} {p : α → Fin 5 → Fin 3}

private theorem saturated {g : α → Nat} (m : ∀ t ∈ D, g t ≤ 8)
    (h : 8*D.length ≤ total D g) : ∀ t ∈ D, g t=8 := by
  induction D with
  | nil => simp
  | cons t l ih =>
    have n (s) (q : s ∈ l) := m s (List.mem_cons_of_mem _ q)
    have le := total_le l g (fun _ => 8) n
    rw [total_const] at le
    have u := m t (by simp)
    rw [total_cons,List.length_cons,Nat.mul_add] at h
    intro s q;rcases List.mem_cons.mp q with rfl|q
    · omega
    exact ih n (by omega) _ q

def pairs (D : List α) (p : α → Fin 5 → Fin 3) (r : Fin 5) :=
  total D fun t => (core (mask p t) r).toNat

private theorem avoid (r k) (small : pairs D p r ≤ 1) :
    ∃ a : Fin 3, (a=1 ∨ a=2) ∧ ∀ t ∈ D, core (mask p t) r = true → p t k ≠ a := by
  let g (a : Fin 3) (t : α) := if core (mask p t) r = true ∧ p t k=a then 1 else 0
  have m (t) (_ : t ∈ D) : g 1 t + g 2 t ≤ (core (mask p t) r).toNat := by
    unfold g
    cases h : core (mask p t) r <;> simp <;> split <;> split <;> first | decide | omega
  have n := total_le D _ _ m
  rw [total_plus] at n
  unfold pairs at small
  obtain ⟨a,v,z⟩ : ∃ a : Fin 3, (a=1 ∨ a=2) ∧ total D (g a)=0 := by
    by_cases e : total D (g 1)=0
    · exact ⟨1,.inl rfl,e⟩
    exact ⟨2,.inr rfl,by omega⟩
  refine ⟨a,v,?_⟩
  intro t ht h u
  have l := below (f:=g a) ht
  rw [z] at l;simp [g,h,u] at l

private theorem doubled (h : Complete D p)
    (sat : ∀ t ∈ D, sumI (cap (mask p t)) = 8) (r : Fin 5) :
    2 ≤ pairs D p r ∨ 2 ≤ pairs D p (r+3) := by
  apply Classical.byContradiction;intro no
  obtain ⟨j,b,x⟩ := avoid r (r+1) (by omega : pairs D p r ≤ 1)
  obtain ⟨i,a,y⟩ := avoid (r+3) r (by omega : pairs D p (r+3) ≤ 1)
  obtain ⟨t,ht,e⟩ := h r i j 1 a b (.inl rfl)
  unfold hit at e;split at e <;> try contradiction
  rename_i ok1
  have g := ((table _).2 (sat t ht)).2 r ok1
  rcases g with ⟨c,d⟩|⟨c,d⟩
  · have ne := x _ ht c
    simp [mask] at d
    simp [match1,d,ne] at e
  have ne := y _ ht c
  simp [mask] at d
  simp [match1,d,ne] at e

private theorem odd5 (f : Fin 5 → Nat) (h : ∀ r, 2 ≤ f r ∨ 2 ≤ f (r+3)) :
    6 ≤ sumI f := by
  have a : 2 ≤ f 0 ∨ 2 ≤ f 3 := h 0
  have b : 2 ≤ f 1 ∨ 2 ≤ f 4 := h 1
  have c : 2 ≤ f 2 ∨ 2 ≤ f 0 := h 2
  have d : 2 ≤ f 3 ∨ 2 ≤ f 1 := h 3
  have e : 2 ≤ f 4 ∨ 2 ≤ f 2 := h 4
  change 6 ≤ f 0+(f 1+(f 2+(f 3+(f 4+0))))
  omega

/-- Forty faces with no intact free triangle need six boxes:
five could only use disjoint doubled edges of a pentagon. -/
theorem six (h : Complete D p) : 6 ≤ D.length := by
  by_cases n : 6 ≤ D.length
  · exact n
  have l := lower h
  have sat := saturated (D:=D) (g:=fun t => sumI (cap (mask p t)))
    (fun t _ => (table _).1) (by omega)
  have up := odd5 _ (doubled h sat)
  unfold pairs at up
  rw [sumI_swap] at up
  have le := total_le D _ (fun _ => 1) (fun t m => Nat.le_of_eq ((table _).2 (sat t m)).1)
  rw [total_const] at le
  omega

end Ternary.Span
