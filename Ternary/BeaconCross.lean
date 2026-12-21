import Ternary.StreamNetwork

namespace Ternary.Beacon
open Active Active.Refine Stream Lower Chart SupportCode
open Active.Refine.Foot Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Nat} {L : List (Box d)} {i : Fin d} {r : Nat} {x : Window d}

/-- The complete graph on occurrences: no diagonal, no quotient by equal values. -/
def duos {α : Type} : List α → (α → α → Nat) → Nat
  | [],_ => 0
  | a::l,f => total l (f a) + duos l f

private theorem member {α : Type} {T : List α} (f : α → Nat) {a : α} (m : a ∈ T) :
    f a ≤ total T f := by
  induction T with
  | nil => contradiction
  | cons b t ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl|v
    · omega
    have := ih v;omega

/-- A nontrivial cut pays on at least n-1 edges, with multiplicities. -/
theorem crossing {α : Type} (V : List α) (C : α → Prop) (f : α → α → Nat) (k : Nat)
    (a : ∃ b ∈ V, C b) (b : ∃ c ∈ V, ¬ C c)
    (cost : ∀ u ∈ V, ∀ v ∈ V, ¬(C u ↔ C v) → k ≤ f u v) :
    (V.length - 1)*k ≤ duos V f := by
  induction V with
  | nil => simp
  | cons t A ih =>
    simp only [List.length_cons,Nat.add_sub_cancel,duos]
    by_cases l : ∃ u ∈ A, C u
    · by_cases p : ∃ v ∈ A, ¬ C v
      · have s := ih l p (fun u h v g => cost u (by simp [h]) v (by simp [g]))
        have m : ∃ u ∈ A, ¬ (C t ↔ C u) := by
          by_cases q : C t
          · obtain ⟨v,g,e⟩ := p;exact ⟨v,g,fun z => e (z.mp q)⟩
          obtain ⟨u,h,e⟩ := l;exact ⟨u,h,fun z => q (z.mpr e)⟩
        obtain ⟨u,h,e⟩ := m
        have y := Nat.le_trans (cost t (by simp) u (by simp [h]) e) (member (f t) h)
        rw [Nat.sub_mul,Nat.one_mul] at s;omega
      have e : ¬C t := by
        obtain ⟨c,h,q⟩ := b
        rcases List.mem_cons.mp h with rfl|z
        · exact q
        exact (p ⟨c,z,q⟩).elim
      have s := total_le A (fun _ => k) (f t) (fun u m =>
        cost t (by simp) u (by simp [m]) fun z => p ⟨u,m,fun y => e (z.mpr y)⟩)
      rw [total_const,Nat.mul_comm] at s;omega
    have e : C t := by
      obtain ⟨c,h,q⟩ := a
      rcases List.mem_cons.mp h with rfl|z
      · exact q
      exact (l ⟨c,z,q⟩).elim
    have s := total_le A (fun _ => k) (f t) (fun u m =>
      cost t (by simp) u (by simp [m]) fun z => l ⟨u,m,z.mp e⟩)
    rw [total_const,Nat.mul_comm] at s;omega

private theorem edge (h : Double L) (r : Nat) (x : Window d) (i : Fin d) :
    ((atPoint L x).length - 1)*Stream.bill L r i x ≤
      duos (atPoint L x) (fun b c => Stream.ends L r b c i) := by
  by_cases use : Uses L r i x
  case neg => simp [Stream.bill,use]
  rw [Stream.bill,ite_eq_left use]
  by_cases z : pairMarks L i x = 0
  · simp [Stream.paid,z]
  have ex : ∃ b ∈ atPoint L x, isPair (axis b i) = 1 := by
    apply Classical.byContradiction; intro no
    have m : pairMarks L i x ≤ total (atPoint L x) (fun _ => 0) := by
      rw [Stream.mark_count];apply total_le;intro b m
      have u : isPair (axis b i) ≠ 1 := fun e => no ⟨b,m,e⟩
      cases j : axis b i <;> simp [j,isPair] at u ⊢
    rw [total_const] at m;omega
  obtain ⟨b,m,p⟩ := ex
  have pos : count L x ≠ 0 := by have := partition L i x;omega
  obtain ⟨a,ma,c,mc,oa,oc,n⟩ := split_marks h use pos
  have opp : ∃ t ∈ atPoint L x, axis t i ≠ axis b i := by
    by_cases e : axis a i = axis b i
    · exact ⟨c,marked.mpr ⟨mc,oc⟩,fun v => n (e.trans v.symm)⟩
    exact ⟨a,marked.mpr ⟨ma,oa⟩,e⟩
  refine crossing _ (fun t => axis t i = axis b i) _ _ ⟨b,m,rfl⟩ opp ?_
  intro u mu v mv cut
  have ne : axis u i ≠ axis v i := fun e => cut (by rw [e])
  simp only [Stream.ends,ite_eq_left (And.intro use.1 ne),Stream.paid]
  split
  · rename_i hole
    have side (t) (e : t ∈ atPoint L x) : isPair (axis t i) = 1 := by
      obtain ⟨q,a⟩ := marked.mp e
      exact Active.Refine.Foot.Offset.Carrier.side hole (carried (u:=axis x i) q (by rw [put_back,a]))
    rw [side u mu,side v mv];omega
  by_cases e : axis u i = axis b i
  · rw [e,p];omega
  have q : axis v i = axis b i := Classical.byContradiction (fun y => cut (iff_of_false e y))
  rw [q,p];omega

theorem completeGraph (h : Double L) (r : Nat) (x : Window d) :
    (count L x-1)*pressure L r x ≤
      duos (atPoint L x) (fun b c => sumI (Stream.ends L r b c)) := by
  have a := sumI_mono (edge h r x)
  rw [sumI_mul,point_size] at a
  apply Nat.le_trans a
  generalize atPoint L x = T
  induction T with
  | nil => simp [duos,sumI_zero]
  | cons t T ih =>
    simp only [duos,sumI_add,sumI_swap]
    exact Nat.add_le_add (Nat.le_refl _) ih

end Ternary.Beacon
