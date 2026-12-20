import Ternary.FeedbackCore

/-! Localizing a deficit to one connected set of productive lines. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)}

inductive Walk (L : List (Box d)) (p : Window d) : Window d → Prop where
  | here : Walk L p p
  | step {c : Window d} {i : Fin d} (start : Walk L p c) (line : serves L i c)
      (v : Cut) : Walk L p (put c i v)

def ClosedOn (L : List (Box d)) (K : Window d → Nat) :=
  ∀ c i, serves L i c → ∀ u, K (put c i u) = K c

theorem fixed_outside {a c : Window d} {i : Fin d}
    (hi : serves L i a) (p : Walk L a c) :
    (∀ j, component L i j = 0 → axis c j = axis a j) ∧
    (∀ j, serves L j c → rank L j = rank L i) := by
  induction p with
  | here =>
    exact ⟨fun _ _ => rfl,fun j hj => Nat.le_antisymm (hj.1.2 i hi.1.1) (hi.1.2 j hj.1.1)⟩
  | @step v j _ hj u ih =>
    have e := ih.2 j hj
    constructor
    · intro k hk
      have ne : j ≠ k := by
        intro eq; subst k
        have : component L i j = 1 := ite_eq_left (same_component e.symm)
        omega
      rw [axis_put_other _ _ _ _ ne]; exact ih.1 k hk
    · intro k hk
      have hq := keep hj u
      exact (Nat.le_antisymm (hk.1.2 j hq.1.1) (hq.1.2 k hk.1.1)).trans e

theorem size_bound (f : Fin d → Nat) (a : Window d) (K : Window d → Nat)
    (b : ∀ c, K c ≤ 1) (fix : ∀ c, K c ≠ 0 → ∀ j, f j = 0 → axis c j = axis a j) :
    census 1 1 K ≤ 4 ^ sumI f := by
  induction d with
  | zero => exact b ()
  | succ n ih =>
    let M : Window n → Nat := fun c =>
      max (max (K (none,c)) (K (some 0,c))) (max (K (some 1,c)) (K (some 2,c)))
    have small (c : Window n) : M c ≤ 1 := by
      have := b (none,c); have := b (some 0,c); have := b (some 1,c); have := b (some 2,c)
      unfold M; omega
    have next (c : Window n) (nz : M c ≠ 0) (j : Fin n) (fj : f j.succ = 0) :
        axis c j = axis a.2 j := by
      obtain ⟨u,hu⟩ : ∃ u : Cut, K (u,c) ≠ 0 := by
        apply Classical.byContradiction; intro no
        have z (v : Cut) : K (v,c) = 0 := Classical.byContradiction fun h => no ⟨v,h⟩
        simp [M,z] at nz
      simpa only [axis,Fin.cases_succ] using fix (u,c) hu j.succ fj
    have t := ih (fun j => f j.succ) a.2 M small next
    rw [sumI,Nat.pow_add,census]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ t)
    rw [←census_mul]
    apply census_mono
    intro c
    by_cases hz : f 0 = 0
    · have force (u : Cut) : u ≠ a.1 → K (u,c) = 0 := by
        intro ne
        apply Nat.eq_zero_of_not_pos
        intro pos
        exact ne (fix (u,c) (Nat.ne_of_gt pos) 0 hz)
      have h0 := force none; have h1 := force (some 0)
      have h2 := force (some 1); have h3 := force (some 2)
      rw [hz,Nat.pow_zero,Nat.one_mul]
      unfold M
      cases ha : a.1 with
      | none => simp [ha] at h1 h2 h3; omega
      | some v =>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with ev|ev|ev <;> subst v <;>
          simp [ha] at h0 h1 h2 h3 <;> omega
    · apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 4 ≤ 4^(f 0) from
        Nat.pow_le_pow_right (show 0<4 by decide) (show 1 ≤ f 0 by omega)))
      unfold M; omega

theorem point_lower (f : Window d → Nat) (a : Window d) : f a ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [census]; apply Nat.le_trans _ (ih _ a.2)
    change f (a.1,a.2) ≤ _
    cases ha : a.1 with
    | none => omega
    | some v =>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with ev|ev|ev <;> subst v <;> omega

theorem minimal (f g : Window d → Nat) (bad : census 1 1 f < census 1 1 g)
    (L : List (Box d)) :
    ∃ K : Window d → Nat, (∀ c, K c ≤ 1) ∧ ClosedOn L K ∧
      census 1 1 (fun c => K c * f c) < census 1 1 (fun c => K c * g c) ∧
      ∀ a c, K a ≠ 0 → K c ≠ 0 → Walk L a c := by
  classical
  suffices ∀ n, ∀ K : Window d → Nat, (∀ c, K c ≤ 1) → ClosedOn L K →
      census 1 1 (fun c => K c * f c) < census 1 1 (fun c => K c * g c) →
      census 1 1 K = n → ∃ M : Window d → Nat, (∀ c, M c ≤ 1) ∧ ClosedOn L M ∧
        census 1 1 (fun c => M c * f c) < census 1 1 (fun c => M c * g c) ∧
        ∀ a c, M a ≠ 0 → M c ≠ 0 → Walk L a c from
      this _ (fun _ => 1) (fun _ => Nat.le_refl _) (fun _ _ _ _ => rfl) (by simpa) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K b closed loss vol
    by_cases ok : ∀ a c, K a ≠ 0 → K c ≠ 0 → Walk L a c
    · exact ⟨K,b,closed,loss,ok⟩
    obtain ⟨a,c,ka,kc,no⟩ : ∃ a c, K a ≠ 0 ∧ K c ≠ 0 ∧ ¬Walk L a c := by
      apply Classical.byContradiction; intro hn
      exact ok (fun a c ha hc => Classical.byContradiction fun nn => hn ⟨a,c,ha,hc,nn⟩)
    let X := fun v => if Walk L a v then K v else 0
    let Y := fun v => if Walk L a v then 0 else K v
    have add (v) : X v + Y v = K v := by unfold X Y; split <;> omega
    have cut (v i) (s : serves L i v) (u) :
        Walk L a (put v i u) ↔ Walk L a v := by
      constructor
      · intro hx
        simpa only [put_twice,put_back] using Walk.step hx (keep s u) (axis v i)
      · exact fun e => .step e s u
    have xs : ClosedOn L X := by intro v i s u; simp [X,cut v i s u,closed v i s u]
    have ys : ClosedOn L Y := by intro v i s u; simp [Y,cut v i s u,closed v i s u]
    have parts (p : Window d → Nat) : census 1 1 (fun v => X v*p v) +
        census 1 1 (fun v => Y v*p v) = census 1 1 (fun v => K v*p v) := by
      rw [←census_add]; simp only [←Nat.add_mul,add]
    have total := congrArg (census 1 1) (funext add)
    rw [census_add,vol] at total
    have posX := point_lower X a
    rw [show X a = K a from ite_eq_left Walk.here] at posX
    have posY := point_lower Y c
    rw [show Y c = K c from ite_eq_right no] at posY
    have := parts f
    have := parts g
    by_cases test : census 1 1 (fun c => X c * f c) < census 1 1 (fun c => X c * g c)
    · exact ih _ (by omega : census 1 1 X < n) X (fun v => by have := add v; have := b v; omega)
        xs test rfl
    exact ih _ (by omega : census 1 1 Y < n) Y (fun v => by have := add v; have := b v; omega)
      ys (by omega) rfl

structure Island (L : List (Box d)) (K : Window d → Nat) (a : Window d) (i : Fin d) : Prop where
  binary : ∀ c, K c ≤ 1
  closed : ClosedOn L K
  root : K a = 1
  hole : count L a = 0
  direction : serves L i a
  connected : ∀ c, K c ≠ 0 → Walk L a c
  fixed : ∀ c, K c ≠ 0 → ∀ j, component L i j = 0 → axis c j = axis a j
  size : census 1 1 K ≤ 4 ^ sumI (component L i)

theorem isolate (h : Double L) (small : L.length < 2^d) :
    ∃ K a i, Island L K a i ∧ census 1 1 (fun c => K c * count L c) < census 1 1 K := by
  classical
  have e := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d)
  rw [← Nat.mul_pow] at e
  have bad : census 1 1 (count L) < census 1 1 (fun _ : Window d => 1) := by
    rw [census_count,census_const,Nat.one_mul]; exact e
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  simp only [Nat.mul_one] at loss
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss; apply census_mono; intro v
    by_cases nz : K v = 0
    · simp [nz]
    have p : count L v ≠ 0 := fun hz => no ⟨v,nz,hz⟩
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨i,hi⟩ := live_at h z
  have fix (v) (hv : K v ≠ 0) := (fixed_outside hi (path a v ha hv)).1
  exact ⟨K,a,i,⟨b,cl,by have := b a; omega,z,hi,fun c => path a c ha,fix,
    size_bound _ _ _ b fix⟩,loss⟩

end Ternary.Active.Refine
