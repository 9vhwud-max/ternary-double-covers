import Ternary.SpanShift

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}
variable {v : Fin 5 → Fin 3} {e : Box d}

def flank (v : Fin 5 → Fin 3) (p q : Fin 3) (i : Fin 5) :=
  if i=2 then p else if i=4 then q else v i

private def inner (x : Window d) (b c t : Box d) (f : Fin 5 → Fin d) (v : Fin 5 → Fin 3) :=
  Remote x t f ∧ ∀ i, Mid i → Ink x b c t (f i) (v i)

private theorem evaluate {p q : Fin 3} (z : Plot x b c f (flank v p q) y) (m : t ∈ L) :
    oddHit y t =
    flag (inner x b c t f v ∧ Ink x b c t (f 2) p ∧ Ink x b c t (f 4) q) := by
  have iff : oddHit y t = 1 ↔
      inner x b c t f v ∧ Ink x b c t (f 2) p ∧ Ink x b c t (f 4) q := by
    constructor
    · intro a
      have s := Carrier.marked.mpr ⟨m,a⟩
      have r (i) : Ink x b c t (f i) (flank v p q i) := by
        have h := at_side s (f i)
        rwa [z.1] at h
      refine ⟨⟨fun i no => ?_,fun i hi => ?_⟩,r 2,r 4⟩
      · have h := at_side s i
        rwa [z.2 _ no] at h
      rcases hi with l|l|l <;> subst i <;> exact r _
    rintro ⟨⟨o,h⟩,a,g⟩
    apply (Carrier.marked.mp (z.hit m o ?_)).2
    intro i;rcases fiveCases i with rfl|rfl|rfl|rfl|rfl
    · exact h 0 (.inl rfl)
    · exact h 1 (.inr (.inl rfl))
    · exact a
    · exact h 3 (.inr (.inr rfl))
    exact g
  unfold flag;split
  · exact iff.mpr (by assumption)
  rename_i n
  have n : oddHit y t ≠ 1 := fun u => n (iff.mp u)
  unfold oddHit at *;omega

private theorem bitOdd (r p q u z : Prop) :
    (flag (r ∧ p ∧ u) + flag (r ∧ p ∧ z) + flag (r ∧ q ∧ u) + flag (r ∧ q ∧ z)) % 2 =
      flag (r ∧ ((p ∧ ¬q) ∨ (q ∧ ¬p)) ∧ ((u ∧ ¬z) ∨ (z ∧ ¬u))) := by
  by_cases a : r
  case neg => simp [flag,a]
  by_cases h : p <;> by_cases j : q <;> by_cases k : u <;> by_cases n : z <;>
    simp [flag,a,h,j,k,n]

private theorem modAdd {A : Type} (l : List A) {f g : A → Nat}
    (m : ∀ t ∈ l, f t % 2 = g t) : total l f % 2 = total l g % 2 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have := ih (fun s hs => m s (List.mem_cons_of_mem _ hs))
    have := m t (by simp)
    rw [total_cons,total_cons];omega

noncomputable def movers (L : List (Box d)) (x : Window d) (b c : Box d)
    (f : Fin 5 → Fin d) (v : Fin 5 → Fin 3) :=
  total L (fun t => flag (PassAt x b c t f v))

theorem evenFace (cov : Double L) (w : Wheel L x b f) (c : Box d) (v : Fin 5 → Fin 3) :
    movers L x b c f v % 2 = 0 := by
  obtain ⟨y,a⟩ := HubBox.draw w c (flank v 1 1)
  obtain ⟨z,g⟩ := HubBox.draw w c (flank v 1 2)
  obtain ⟨m,l⟩ := HubBox.draw w c (flank v 2 1)
  obtain ⟨n,r⟩ := HubBox.draw w c (flank v 2 2)
  let J := fun t => oddHit y t + oddHit z t + oddHit m t + oddHit n t
  have q (t) (ht : t ∈ L) : J t % 2 = flag (PassAt x b c t f v) := by
    unfold J
    rw [evaluate a ht,evaluate g ht,evaluate l ht,evaluate r ht,bitOdd]
    apply congrArg flag;apply propext
    unfold PassAt Gate inner CrossBit; exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  unfold movers
  rw [←modAdd L q]
  unfold J;rw [total_plus,total_plus,total_plus]
  have e (u : Window d) : total L (oddHit u) % 2 = 0 := by
    have := carry_formula cov u; omega
  have := e y;have := e z;have := e m;have := e n;omega

theorem once (q : Centre L y b c) : total L (fun a => flag (a=b)) = 1 := by
  have a := q.2.1
  have e := (Carrier.marked.mp a).2
  have eq (R : List (Box d)) : total R (fun t => flag (t=b)) =
      total (atPoint R y) (fun t => flag (t=b)) := by
    induction R with
    | nil => rfl
    | cons t l ih =>
      by_cases g : oddHit y t = 1
      · simp [atPoint,g] at ih ⊢;exact ih
      have ne : t ≠ b := fun z => g (z.symm ▸ e)
      simp [atPoint,g,flag,ne] at ih ⊢;exact ih
  obtain ⟨r,s,p⟩ := two q.1
  have v := q.2.2.1
  have ne := q.2.2.2
  rw [eq,p,total_cons,total_cons,total_nil]
  simp only [p,List.mem_cons,List.not_mem_nil,or_false] at a v
  unfold flag; split <;> split <;> first | decide | grind

theorem nextPass (cov : Double L) (w : Wheel L x b f)
    (p : PassAt x b c e f v) (one : total L (fun t => flag (t=e)) = 1) :
    ∃ t ∈ L, t ≠ e ∧ PassAt x b c t f v := by
  apply Classical.byContradiction;intro no
  have eq (t) (m : t ∈ L) : flag (PassAt x b c t f v) = flag (t=e) := by
    by_cases r : t=e
    · subst t;rw [flagged p,flagged rfl]
    have n : ¬ PassAt x b c t f v := fun z => no ⟨t,m,r,z⟩
    simp [flag,n,r]
  have u := total_le L _ _ (fun t m => Nat.le_of_eq (eq t m))
  have l := total_le L _ _ (fun t m => Nat.le_of_eq (eq t m).symm)
  have h := evenFace cov w c v
  unfold movers at h
  rw [Nat.le_antisymm u l,one] at h;contradiction

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
