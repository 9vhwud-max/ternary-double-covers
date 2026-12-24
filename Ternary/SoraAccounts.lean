import Ternary.SoraTickets

/-! Exact exceptional price for a five-occurrence triple with three active projections. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def Distinct (i j k : Fin d) := i ≠ j ∧ i ≠ k ∧ j ≠ k

def size3 (L : List (Box d)) (i j k : Fin d) :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then count L i j k else 0

def Six (F : Fin d → Fin d → Fin d → Nat) (i j k : Fin d) :=
  F i j k + F j i k + F i k j + F k i j + F j k i + F k j i

theorem six12 (F : Fin d → Fin d → Fin d → Nat) (i j k : Fin d) :
    Six F i j k = Six F j i k := by unfold Six; omega

theorem six23 (F : Fin d → Fin d → Fin d → Nat) (i j k : Fin d) :
    Six F i j k = Six F i k j := by unfold Six; omega

theorem size12 (L : List (Box d)) (i j k : Fin d) :
    size3 L i j k = size3 L j i k := by
  unfold size3 count; rw [cube12 i j]; split <;> split <;> grind

theorem size23 (L : List (Box d)) (i j k : Fin d) :
    size3 L i j k = size3 L i k j := by
  unfold size3 count; rw [cube23 i j]; split <;> split <;> grind

def Five (L : List (Box d)) (i j k : Fin d) : Prop :=
  Loose L i j k ∧ count L i j k = 5 ∧ Active L i j k ∧ Active L j i k ∧ Active L i k j

noncomputable def extra (L : List (Box d)) (i j k : Fin d) : Nat := by
  classical
  exact if Five L i j k then 1 else 0

private theorem mark (F : Fin d → Fin d → Fin d → Nat)
    (h : ¬ Distinct i j k) (p : ∀ a b c, ¬ Distinct a b c → F a b c = 0) :
    Six F i j k = 0 := by
  unfold Distinct at h p
  unfold Six
  rw [p i j k h,p j i k (by grind),p i k j (by grind),p k i j (by grind),
    p j k i (by grind),p k j i (by grind)]

theorem no_ticket (h : ¬ Distinct i j k) : ticket L s o i j k = 0 := by
  unfold ticket
  split
  · next t => exact (h ⟨t.1.ne,t.2.1,t.2.2.1⟩).elim
  · split
    · next t => exact (h ⟨t.1.ij,t.1.ik,t.1.jk⟩).elim
    · split
      · next t => exact (h ⟨t.1.ne,t.2.2.1,t.2.1.ne.symm⟩).elim
      · rfl

theorem ticket_end (a : Xij L i k ≠ 0) : ticket L s o i j k = 0 := by
  unfold ticket
  split
  · next t => exact (a (t.1.out k t.2.2.1.symm)).elim
  · split
    · next t => exact (a t.1.b).elim
    · split
      · next t => exact (a (t.1.out k t.2.1.ne)).elim
      · rfl

theorem ticket_fork (a : Xij L j k ≠ 0) :
    ticket L s o i j k = 0 ∨ (ticket L s o i j k = 1 ∧ 2 ≤ count L i j k) := by
  unfold ticket
  rw [ite_eq_right (fun t => a t.2.2.2),ite_eq_right (fun t => a t.1.c)]
  split
  · next e => exact .inr ⟨rfl,e.2.2.2⟩
  · exact .inl rfl

theorem no_side (h : ¬ Block L s i j) (a : Xij L i j ≠ 0) :
    ticket L s o i j k = 0 := by
  unfold ticket
  rw [ite_eq_right (fun t => h t.1),ite_eq_right (fun t => a t.1.a),
    ite_eq_right (fun t => h t.1)]

theorem one_side (H : Hub L s o) (a : Xij L i j ≠ 0)
    (ik : i ≠ k) (jk : j ≠ k) (b : Xij L i k = 0) (c : Xij L j k = 0) :
    ticket L s o i j k + ticket L s o j i k ≤ count L i j k := by
  have e : Xij L j i ≠ 0 := by rwa [Xij_symm]
  by_cases p : Block L s i j
  · rw [p.ticket_eq ik jk c]
    by_cases q : Block L s j i
    · rw [q.ticket_eq jk ik b]; exact p.budget q H ik jk
    · rw [no_side q e,Nat.add_zero]; exact p.single_cost H ik jk c
  · rw [no_side p a,Nat.zero_add]
    by_cases q : Block L s j i
    · rw [q.ticket_eq jk ik b]
      have z := q.single_cost H jk ik b
      unfold count at z ⊢; rwa [cube12 j i] at z
    · rw [no_side q e]; omega

theorem matched_cap (H : Hub L s o) (h : Distinct i j k) (a : Xij L i j ≠ 0) :
    Six (ticket L s o) i j k ≤ size3 L i j k := by
  have e : Xij L j i ≠ 0 := by rwa [Xij_symm]
  unfold Distinct at h; unfold Six size3
  rw [ite_eq_left h,ticket_end (j := k) a,ticket_end (j := k) e]
  by_cases b : Xij L i k = 0
  · by_cases c : Xij L j k = 0
    · have t : ticket L s o k i j = 0 := by
        unfold ticket
        rw [ite_eq_right (fun x => a x.2.2.2),ite_eq_right (fun x => a x.1.c),
          ite_eq_right (fun x => x.1.heavy ((Xij_symm L _ _).trans b))]
      have u : ticket L s o k j i = 0 := by
        unfold ticket
        rw [ite_eq_right (fun x => e x.2.2.2),ite_eq_right (fun x => e x.1.c),
          ite_eq_right (fun x => x.1.heavy ((Xij_symm L _ _).trans c))]
      have := one_side H a h.2.1 h.2.2 b c
      omega
    · have r : Xij L k j ≠ 0 := by rwa [Xij_symm]
      rw [ticket_end (j := i) c,ticket_end (j := i) r]
      have p := ticket_fork (s := s) (o := o) (i := i) c
      have q := ticket_fork (s := s) (o := o) (i := k) e
      have t : count L k j i = count L i j k := by unfold count; rw [cube13 k j i]
      omega
  · have r : Xij L k i ≠ 0 := by rwa [Xij_symm]
    rw [ticket_end (j := j) b,ticket_end (j := j) r]
    have p := ticket_fork (s := s) (o := o) (i := j) b
    have q := ticket_fork (s := s) (o := o) (i := k) a
    have t : count L j i k = count L i j k := by unfold count; rw [cube12 j i]
    have z : count L k i j = count L i j k := by unfold count; rw [cube12 k i,cube23 i k]
    omega

theorem ordinary_cap (H : Hub L s o) (h : ¬ Loose L i j k) :
    Six (ticket L s o) i j k ≤ size3 L i j k := by
  by_cases t : Distinct i j k
  · by_cases a : Xij L i j = 0
    · by_cases b : Xij L i k = 0
      · have c : Xij L j k ≠ 0 := fun c => h ⟨t.1,t.2.1,t.2.2,a,b,c⟩
        rw [six12 _ i j k,six23 _ j i k,size12 _ i j k,size23 _ j i k]
        exact matched_cap H ⟨t.2.2,t.1.symm,t.2.1.symm⟩ c
      · rw [six23 _ i j k,size23 _ i j k]
        exact matched_cap H ⟨t.2.1,t.1,t.2.2.symm⟩ b
    · exact matched_cap H t a
  · rw [mark _ t (fun _ _ _ u => no_ticket u)]
    exact Nat.zero_le _

end Ternary.Sora
