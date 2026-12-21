import Ternary.HubBox

/-! Equality at a five-gold crossing. -/

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {b c e f : Box d}

noncomputable def g (L : List (Box d)) (x : Window d) (i : Fin d) :=
  if Gold L i x then 1 else 0

def Regular (L : List (Box d)) (x : Window d) (b : Box d) :=
  ∀ i, Gold L i x → ∀ j, serves L j (flip b x i) → Step L j (flip b x i)

def Quiet (L : List (Box d)) (x : Window d) (b : Box d) :=
  ∀ i j, Gold L i x → Gold L j x → i ≠ j → count L (flip b (flip b x i) j) ≤ 2

theorem saturated (w : Five L) (n : rich L x = 5) (h : Gold L i x)
    (p : serves L j (flip b x i)) : Gold L j x := by
  have path := linked (keep (step_gold h).1 (switch (axis b i) (axis x i))) p
  apply Classical.byContradiction; intro no
  have less (k) : g L x k + (if k=j then 1 else 0) ≤ component L i k := by
    by_cases q : k=j
    · subst k; simp [g,no,component,path]
    rw [ite_eq_right q,Nat.add_zero]
    by_cases v : Gold L k x
    · simp [g,v,component,linked (step_gold h).1 (step_gold v).1]
    simp [g,v]
  have := sumI_mono less
  rw [sumI_add,sumI_delta] at this
  have : sumI (g L x) = 5 := n
  have := w i
  omega

theorem order (s t : Side) (u : Cut) (p : isPair s = 1) (q : isPair t = 1)
    (ne : s ≠ t) (hs : edge s u = 1) (ht : edge t u = 1) (f : Cut → Nat) :
    sum4 f = f none + f u + f (switch s u) + f (switch t u) := by
  cases s <;> cases t <;> try contradiction
  rename_i r w
  cases u
  · have a : ∀ v : Fin 3, edge (.omitOne v) none = 0 := by decide
    rw [a] at hs; contradiction
  rename_i v
  have choice (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases choice r with rfl|rfl|rfl <;> rcases choice w with rfl|rfl|rfl <;>
    rcases choice v with rfl|rfl|rfl <;> try contradiction
  all_goals simp [edge,overlap,Side.hit,switch,sum4,sum3] at hs ht ⊢ <;> omega

theorem profile (cov : Double L) (p : Centre L x b c) (h : Gold L i x)
    (n : crowd L x = 5) :
    crowd L (flip b x i) + crowd L (flip c x i) = 6 ∧
    2 ≤ crowd L (flip b x i) ∧ crowd L (flip b x i) ≤ 4 := by
  obtain ⟨pb,pc,ne⟩ := p.sides cov (step_gold h)
  obtain ⟨u,v⟩ := h.2
  have eq := v.2.1
  rw [axis_put_self] at eq
  subst u
  obtain ⟨a,r,t,z,nd,ha,_,_,_,ka,pat⟩ := v.1.2.2.2.2
  simp only [put_twice] at ha ka pat
  let F := fun u => crowd L (put x i u)
  let N := fun u => count L (put x i u)
  change N a = 0 at ha
  have atStar : a = none := by
    cases a with
    | none => rfl
    | some k =>
      have := pos_of_pure v k
      rw [put_twice] at this
      unfold N at ha; omega
  subst a
  have ord (f : Cut → Nat) : sum4 f = f none + f r + f t + f z := by
    cases r <;> cases t <;> cases z <;> simp [List.nodup_cons] at nd
    rename_i r t z
    exact reorder ⟨nd.1.1,nd.1.2,nd.2⟩ _
  have both (f : Cut → Nat) : f (axis x i) + f (switch (axis b i) (axis x i)) +
      f (switch (axis c i) (axis x i)) = f r + f t + f z := by
    have := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i) f
    have := ord f; omega
  have l := both F
  have r1 := both (fun u => F u - 4)
  have r2 := both (fun u => 2 - F u)
  simp only [F,put_back,n] at l r1 r2
  unfold pattern at pat
  unfold Chart.flip
  omega

theorem full_sum {f g : Fin d → Nat} (le : ∀ k, f k ≤ g k)
    (same : sumI f = sumI g) (k : Fin d) : f k = g k := by
  apply Nat.le_antisymm (le k)
  apply Nat.le_of_not_lt
  intro h
  have t (i) : f i + (if i=k then 1 else 0) ≤ g i := by
    by_cases p : i=k
    · subst i; simp; omega
    simp [p,le i]
  have := sumI_mono t
  rw [sumI_add,sumI_delta] at this
  omega

theorem five (w : Five L) (n : rich L x = 5) : crowd L x = 5 := by
  have := limited L x
  have := subset L x
  have := Carrier.cap w x
  omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
