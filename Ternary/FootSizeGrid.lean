import Ternary.FootCore
import Ternary.IslandSizeSplit

/-! Exclude a full three-by-three crossing. This does not assume
the same missing letter on all axes or constant positive counts. -/
namespace Ternary.Active.Refine.Foot
open Lower hiding slice
open SmallGrid Chart
variable {d : Nat} {L : List (Box d)} {P : Window d → Nat}
    {M : Fin d → Window d → Nat} {i j : Fin d}

structure Grid (L : List (Box d)) (P : Window d → Nat)
    (M : Fin d → Window d → Nat) : Prop where
  bin : ∀ x, P x ≤ 1
  marks : Marks P M
  active : ∀ i c, allAt i (M i) c ≠ 0 →
    field L i c % 2 = 1 ∧ (P c=0 → count L c=0)
  marked : ∀ i c, M i c ≠ 0 → count L c=0
  one : ∀ i j, i≠j → ∀ c, count L c=0 → allAt i (M i) c + allAt j (M j) c ≤ 1

theorem Grid.restrict (g : Grid L P M) (i : Fin d) (u : Cut) :
    Grid L (slice P i u) (sectionM M i u) := by
  refine ⟨?_,mark_slice g.marks i u,?_,?_,?_⟩
  case refine_3 =>
    intro j c nz
    by_cases e : j=i
    · simp [sectionM,e] at nz
    apply g.marked j
    intro h
    simp [sectionM,e,slice,h] at nz
  case refine_4 =>
    intro j k ne c hz
    have mono (t) : allAt t (sectionM M i u t) c ≤ allAt t (M t) c := by
      by_cases eq : t=i
      · simp [allAt,sum4,sum3,sectionM,eq]
      by_cases x : axis c i=u <;>
        simp [allAt,sum4,sum3,sectionM,eq,slice,axis_put_other _ _ _ _ eq,x]
    exact Nat.le_trans (Nat.add_le_add (mono j) (mono k)) (g.one j k ne c hz)
  · intro x
    have := g.bin x
    unfold slice; split <;> omega
  intro j c nz
  by_cases eq : j=i
  · simp [allAt,sectionM,eq,sum4,sum3] at nz
  by_cases x : axis c i = u
  · simp only [allAt,sum4,sum3,sectionM,ite_eq_right eq,slice,
      axis_put_other _ _ _ _ eq,ite_eq_left x] at nz
    simpa [slice,x] using g.active j c nz
  simp [allAt,sum4,sum3,sectionM,eq,slice,axis_put_other _ _ _ _ eq,x] at nz

theorem Runs.grid {K : Window d → Nat} (r : Runs L K M) (h : Double L) :
    Grid L (fun c => K c * occupied L c) M := by
  constructor
  · intro x
    have := r.binary x; unfold occupied; split <;> omega
  · intro i c
    by_cases nz : allAt i (M i) c = 0
    · exact .inl nz
    have one := r.unit h i c
    have odd := odd_unique h i c (r.line i c nz).1.1.1
    have full (u) : K (put c i u) = 1 := by
      apply (r.line i (put c i u) _).2
      simpa only [allAt,sum4,sum3,put_twice] using nz
    have sep (u) : emptyAt L (put c i u)+occupied L (put c i u) = 1 := by
      unfold emptyAt occupied; split <;> omega
    have := sep none
    have := sep (some 0)
    have := sep (some 1)
    have := sep (some 2)
    right
    refine ⟨by omega,?_⟩
    simp only [allAt,sum4,sum3,full,Nat.one_mul] at odd ⊢
    omega
  · intro i c nz
    obtain ⟨e,x⟩ := r.line i c nz
    refine ⟨e.1.1,?_⟩
    rw [x,Nat.one_mul]; unfold occupied; split <;> omega

  · intro i c nz
    have := sumI_ge (fun j => M j c) i
    rw [r.mark] at this
    unfold emptyAt at this; split at this <;> omega
  · intro i j ne c z
    rw [r.own h c z i,r.own h c z j]
    have row (t) : M i c * (if t=i then 1 else 0) + M j c * (if t=j then 1 else 0) ≤ M t c := by
      by_cases ti : t=i
      · subst t; simp [ne]
      by_cases tj : t=j
      · subst t; simp [ti]
      simp [ti,tj]
    have p := sumI_mono row
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.mul_one,r.mark,
      emptyAt,ite_eq_left z,Nat.mul_one] at p
    exact Nat.le_trans p (r.binary c)

private theorem full_fibres (g : Grid L P M)
    (eq : 3*census 1 1 (M i) = census 1 1 P) (c : Window d) :
    3*allAt i (M i) c = allAt i P c := by
  let D := fun x => allAt i P x - 3*allAt i (M i) x
  have whole : (fun x => D x+3*allAt i (M i) x) = allAt i P := by
    funext x
    have := g.marks i x
    unfold D; omega
  have s := congrArg (census 1 1) whole
  rw [census_add,census_mul,average,average] at s
  have p := point_lower D c
  have := g.marks i c
  unfold D at *
  omega

private theorem cover (g : Grid L P M)
    (eq : 3*census 1 1 (M i) = census 1 1 P) {c : Window d} (nz : P c≠0) :
    allAt i (M i) c ≠ 0 ∧ 3 ≤ allAt i P c := by
  obtain ⟨b,e,f,_,_,he⟩ := arrange (fun _ => 0) (axis c i)
  have s : 0 < allAt i P c := by
    rw [allAt,←he,put_back]; omega
  have := full_fibres g eq c
  omega

private theorem along (g : Grid L P M) (ne : i≠j)
    (eq : 3*census 1 1 (M j)=census 1 1 P)
    {x : Window d} (many : 3 ≤ allAt i P x) (u : Cut) :
    field L j (put x i u)%2=1 := by
  have row (t) : P (put x i t) ≤ field L j (put x i t)%2 := by
    by_cases nz : P (put x i t)≠0
    · rw [(g.active j _ (cover g eq nz).1).1]; exact g.bin _
    omega
  have := row none
  have := row (some 0)
  have := row (some 1)
  have := row (some 2)
  have parity := field_line L x j i (Ne.symm ne)
  simp only [allAt,sum4,sum3] at many parity
  cases u with
  | none => omega
  | some t =>
    rcases (by omega : t=0 ∨ t=1 ∨ t=2) with e|e|e <;> subst t <;> omega

theorem Grid.no_square (h : Double L) (g : Grid L P M) (ne : i≠j)
    (eqi : 3*census 1 1 (M i) = census 1 1 P)
    (eqj : 3*census 1 1 (M j) = census 1 1 P)
    (pos : 0<census 1 1 P) (u : Cut) (blank : census 1 1 (slice P i u)=0) :
    False := by
  obtain ⟨x,nz⟩ : ∃ x, P x≠0 := by
    apply Classical.byContradiction
    intro no
    have zero : P = fun _ => 0 := by
      funext c; exact Classical.byContradiction fun e => no ⟨c,e⟩
    rw [zero,census_const,Nat.zero_mul] at pos; contradiction
  have a := along g ne eqj (cover g eqi nz).2 u
  have hole (t : Cut) : P (put x j t) ≤ emptyAt L (put (put x i u) j t) := by
    by_cases p : P (put x j t)≠0
    · have m := (cover g eqi p).1
      have n : allAt i (M i) (put (put x j t) i u) ≠ 0 := by
        simpa only [allAt,sum4,sum3,put_twice] using m
      have z := point_lower (slice P i u) (put (put x j t) i u)
      rw [blank,slice,axis_put_self,ite_eq_left rfl] at z
      have v := (g.active i _ n).2 (Nat.eq_zero_of_le_zero z)
      rw [put_comm _ _ _ _ _ ne,emptyAt,ite_eq_left v]
      exact g.bin _
    omega
  have q := odd_unique h j (put x i u) a
  have r := (cover g eqj nz).2
  have := hole none
  have := hole (some 0)
  have := hole (some 1)
  have := hole (some 2)
  simp only [allAt,sum4,sum3] at q r
  omega

end Ternary.Active.Refine.Foot
