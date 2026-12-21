import Ternary.SpanSix

namespace Ternary.Span
open Chart Lower
variable {α : Type} {D : List α} {p : α → Fin 5 → Fin 3}

/-- Odd multiplicities, including repetitions of an actual box. -/
def Odd (D : List α) (p : α → Fin 5 → Fin 3) :=
  ∀ r i j k, (i=1 ∨ i=2) → (j=1 ∨ j=2) → (k=1 ∨ k=2) →
    total D (hit p r i j k) % 2 = 1

private theorem has1 {f : α → Nat} (u : ∀ t, f t ≤ 1)
    (v : total D f % 2 = 1) : ∃ t ∈ D, f t=1 := by
  induction D with
  | nil => simp at v
  | cons t D ih =>
    by_cases h : f t = 1
    · exact ⟨t,List.mem_cons_self,h⟩
    have := u t
    have z : f t = 0 := by omega
    simp only [total_cons,z,Nat.zero_add] at v
    obtain ⟨s,m,e⟩ := ih v
    exact ⟨s,List.mem_cons_of_mem _ m,e⟩

theorem Odd.complete (h : Odd D p) : Complete D p := by
  intro r i j k u v w
  apply has1 _ (h r i j k u v w)
  intro t
  unfold hit match1
  repeat' split <;> first | decide | skip

theorem Odd.evenRow (h : Odd D p) (r) : total D (fun t => cap (mask p t) r) % 2 = 0 := by
  have a : (1:Fin 3)=1 ∨ (1:Fin 3)=2 := .inl rfl
  have b : (2:Fin 3)=1 ∨ (2:Fin 3)=2 := .inr rfl
  have := h r _ _ _ a a a; have := h r _ _ _ a a b
  have := h r _ _ _ a b a; have := h r _ _ _ a b b
  have := h r _ _ _ b a a; have := h r _ _ _ b a b
  have := h r _ _ _ b b a; have := h r _ _ _ b b b
  simp only [← hits8,all8,total_plus]
  omega

theorem modTotal {f g : α → Nat} (h : ∀ t ∈ D, f t % 2 = g t % 2) :
    total D f % 2 = total D g % 2 := by
  induction D with
  | nil => rfl
  | cons t D ih =>
    have := ih (fun s m => h s (List.mem_cons_of_mem _ m))
    have := h t List.mem_cons_self
    simp only [total_cons];omega

def fixed (a : Fin 5 → Bool) := cap a 0 % 2

def active (a : Fin 5 → Bool) (r : Fin 5) := if cap a r ≥ 2 then 1 else 0

def Budget (a : Fin 5 → Bool) :=
  sumI (cap a) + 3*fixed a ≤ 8 ∧
  sumI (cap a) + 2*sumI (active a) + 7*fixed a ≤ 12 ∧
  ∀ r, cap a r ≤ fixed a + 4*active a r

theorem byMask {Q : (Fin 5 → Bool) → Prop}
    (h : ∀ a b c d e, Q (vec a b c d e)) (a : Fin 5 → Bool) : Q a := by
  have eq : a = vec (a 0) (a 1) (a 2) (a 3) (a 4) := by
    funext i; rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [eq];exact h _ _ _ _ _

theorem budget (a) : Budget a := by
  apply byMask; unfold Budget;decide +kernel

/-- Any list of six with odd coverage has no wholly fixed word. -/
theorem Odd.noFixed (h : Odd D p) (sz : D.length=6) {t : α} (m : t ∈ D) :
    fixed (mask p t) = 0 := by
  have n := below (f:=fun t => fixed (mask p t)) m
  have e : total D (fun t => fixed (mask p t)) % 2 = 0 := by
    rw [← h.evenRow 0];apply modTotal;intro t _;simp [fixed]
  have lo := lower h.complete
  have a := total_le D _ _ (fun t _ => (budget (mask p t)).1)
  rw [total_plus,total_scale,total_const,sz] at a
  have count (r) : 2 ≤ total D (fun t => active (mask p t) r) := by
    have b := total_le D _ _ (fun t _ => (budget (mask p t)).2.2 r)
    rw [total_plus,total_scale] at b
    have := row h.complete r
    omega
  have c := sumI_mono (f:=fun _ => 2) count
  rw [sumI_swap] at c
  change 10 ≤ total D (fun t => sumI (active (mask p t))) at c
  have b := total_le D _ _ (fun t _ => (budget (mask p t)).2.1)
  rw [total_plus,total_plus,total_scale,total_scale,total_const,sz] at b
  omega

/-- An idle word could be deleted without changing the hits. -/
theorem Odd.noIdle (h : Odd D p) (sz : D.length=6) {t : α} (m : t ∈ D) :
    0 < sumI (cap (mask p t)) := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem m
  apply Classical.byContradiction
  intro q
  have n : Complete (A ++ B) p := by
    intro r i j k a b c
    obtain ⟨s,z,w⟩ := h.complete r i j k a b c
    have d : s ≠ t := by
      rintro rfl
      have := sumI_ge (cap (mask p s)) r
      unfold hit at w
      split at w <;> try contradiction
      rename_i u
      simp only [cap,u,ite_true] at this
      have l : 0 < (1+((mask p s) r).toNat) * (1+((mask p s) (r+1)).toNat) *
          (1+((mask p s) (r+3)).toNat) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
    simp [d] at z
    exact ⟨s,List.mem_append.mpr z,w⟩
  have := six n
  simp only [List.length_append,List.length_cons] at sz this;omega

end Ternary.Span
