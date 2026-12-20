import Ternary.CascadeDefs
import Ternary.LineEnergy

/-! At an uncovered window of the residual class, assign a starred
axis inside the terminal component. All its three letters remain in
the same class and all contributing boxes must use pairs there. -/
namespace Ternary.Active.Refine.Cascade
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {A : Fin d → Prop}
  {x : Window d} {M : Fin d → Window d → Nat} {B : Window d → Nat}

theorem h_outside (a : A i) (x : Window d) (u : Cut) :
    h A (put x i u) = h A x := by
  classical
  unfold h
  apply congrArg sumI
  funext j
  by_cases e : i=j
  · subst j; simp [a]
  simp only [axis_put_other _ _ _ _ e]

theorem h_star (a : ¬ A i) (x : Window d) (v : Fin 3) :
    h A (put x i (some v)) + 1 = h A (put x i none) := by
  classical
  unfold h
  conv => lhs; rhs; rw [←sumI_delta i]
  rw [←sumI_add]
  apply congrArg sumI
  funext j
  by_cases e : i=j
  · subst j; simp [axis_put_self,a]
  simp [axis_put_other _ _ _ _ e,Ne.symm e]

theorem Y_eq : Y L A x = 1 ↔ ¬ ∃ i, A i ∧ field L i x % 2 = 1 := by
  classical
  unfold Y active; split <;> simp_all

theorem outside_odd (x : Window d) : active L A x + Y L A x = 1 := by
  unfold Y active; split <;> decide

theorem complement (L : List (Box d)) (A : Fin d → Prop)
    (B : Window d → Nat) (x : Window d) : Outer L A B x + Keep L A B x = 1 := by
  by_cases a : B x = 0
  · simpa only [Outer,Keep,a,ite_true] using outside_odd (L:=L) (A:=A) x
  by_cases z : count L x = 0 <;> simp [Outer,Keep,a,occupied,emptyAt,z]

theorem starred (cov : Double L) (z : count L x = 0) :
    ∃ i, axis x i = none ∧ field L i x % 2 = 1 := by
  apply Classical.byContradiction; intro no
  have m (i) : term L x i % 2 = (0:Nat)%2 := by
    unfold term; split
    · rename_i a
      have : field L i x % 2 ≠ 1 := fun o => no ⟨i,a,o⟩
      omega
    rfl
  have e : carry L x = 0 := by
    have := mod_sum (g:=fun _ => 0) m
    rw [sumI_zero] at this; exact this
  have c : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  omega

/-- Only local protection of a chosen line at each residual hole is needed.
A terminal component is an easily checked sufficient condition. -/
theorem sink_guard (cov : Double L)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    ∀ x, count L x = 0 → Y L A x = 1 →
      ∃ i, ¬A i ∧ axis x i = none ∧ serves L i x ∧ ∀ v, Y L A (put x i v) = 1 := by
  intro x z b
  have off := Y_eq.mp b
  obtain ⟨i,s,e⟩ := starred cov z
  have a : ¬A i := fun t => off ⟨i,t,e⟩
  refine ⟨i,a,s,⟨⟨e,?_⟩,?_⟩,?_⟩
  · intro j odd
    exact Nat.le_of_eq (tied i j a (fun t => off ⟨j,t,odd⟩))
  · exact ⟨axis x i,by rw [put_back,z]⟩
  intro v
  apply Y_eq.mpr
  rintro ⟨j,t,g⟩
  have f : field L j x % 2 ≠ 1 := fun o => off ⟨j,t,o⟩
  exact sink i j a t ⟨x,v,e,by omega⟩

theorem Setup.of_quiet (cov : Double L) (five : size A = 5)
    (dag : Quiet L A)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) : Setup L A :=
  ⟨five, dag, sink_guard cov tied sink⟩

theorem Setup.of_sink (cov : Double L) (five : size A = 5)
    (dag : ∀ i, A i → sumI (band L A i) ≤ 3)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) : Setup L A :=
  Setup.of_quiet cov five (local_of_width (s:=2) dag) tied sink

theorem pick_guard (guard : ∀ x, count L x = 0 → Keep L A B x = 1 →
    ∃ i, ¬A i ∧ axis x i = none ∧ serves L i x ∧ ∀ u, Keep L A B (put x i u) = 1) : ∃ M, Pick L A M B := by
  classical
  have ex (x) : ∃ q : Option (Fin d),
      (q = none ∧ Keep L A B x * emptyAt L x = 0) ∨
      (∃ i, q = some i ∧ Keep L A B x * emptyAt L x = 1 ∧ ¬A i ∧ axis x i = none ∧
        serves L i x ∧ ∀ v, Keep L A B (put x i v) = 1) := by
    by_cases z : count L x = 0
    · by_cases b : Keep L A B x = 1
      · obtain ⟨i,t⟩ := guard x z b
        exact ⟨some i,.inr ⟨i,rfl,by simp [b,emptyAt,z],t⟩⟩
      have y : Keep L A B x = 0 := by have := complement L A B x; omega
      exact ⟨none,.inl ⟨rfl,by simp [y]⟩⟩
    exact ⟨none,.inl ⟨rfl,by simp [emptyAt,z]⟩⟩
  let q x := Classical.choose (ex x)
  refine ⟨fun i x => if some i = q x then 1 else 0,⟨?_,?_,?_⟩,?_⟩
  · intro x; have := complement L A B x; omega
  · intro x
    rcases Classical.choose_spec (ex x) with ⟨e,y⟩|⟨i,e,y,_⟩ <;>
      simp [q,e,y,sumI_delta,sumI_zero]
  · intro i x
    rcases Classical.choose_spec (ex x) with ⟨e,_⟩|⟨j,e,_,_,_,m⟩
    · simp [q,e]
    by_cases ij : i=j
    · subst j; exact fun _ => m
    simp [q,e,ij]
  intro i x
  rcases Classical.choose_spec (ex x) with ⟨e,_⟩|⟨j,e,_,a,s,_⟩
  · simp [q,e]
  by_cases ij : i=j
  · subst j; exact fun _ => ⟨a,s⟩
  simp [q,e,ij]

theorem pick (_cov : Double L) (u : Setup L A B) : ∃ M, Pick L A M B := pick_guard u.guard

theorem marked (p : Pick L A M B) (m : M i x ≠ 0) : count L x = 0 := by
  have a := sumI_ge (fun j => M j x) i
  rw [p.run.mark] at a
  unfold emptyAt at a; split at a <;> omega

private theorem star_hole (p : Pick L A M B) (m : allAt i (M i) x ≠ 0) :
    ¬ A i ∧ count L (put x i none) = 0 := by
  obtain ⟨v,n⟩ : ∃ v, M i (put x i v) ≠ 0 := by
    apply Classical.byContradiction; intro no
    have f (v) : M i (put x i v) = 0 := Classical.byContradiction fun t => no ⟨v,t⟩
    simp [allAt,sum4,sum3,f] at m
  obtain ⟨a,e⟩ := p.star i _ n
  rw [axis_put_self] at e
  subst v
  exact ⟨a,marked p n⟩

theorem bound_size (cov : Double L) (five : size A = 5) (p : Pick L A M B)
    {x : Window d} {b : Box d} (mem : b ∈ L) (hit : oddHit x b = 1) :
    Foot.degree M x + k A b ≤ 5 := by
  classical
  rw [←five]
  unfold Foot.degree k size
  rw [←sumI_add]
  apply sumI_mono
  intro i
  by_cases m : allAt i (M i) x = 0
  · rw [m]; split <;> omega
  obtain ⟨a,z⟩ := star_hole p m
  have y : oddHit (put x i none) b = 0 := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    rw [eq] at z
    simp only [count,total,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at z
    omega
  obtain ⟨r,s⟩ := factor x b i
  have e := s (axis x i)
  rw [put_back] at e
  have pair : isPair (axis b i) = 1 := by
    unfold oddHit at hit y
    rw [s] at y
    rw [e,Nat.mul_mod] at hit
    cases t : axis b i with
    | one v =>
      have single (q : Fin 3) : overlap none (.one q)=1 := by revert q; decide
      rw [t,single,Nat.one_mul] at y
      rw [y,Nat.mul_zero] at hit; contradiction
    | omitOne _ => rfl
  rw [ite_eq_left a,ite_eq_left a,pair]
  exact p.run.unit cov i x

theorem bound_box (cov : Double L) (u : Setup L A B) (p : Pick L A M B)
    {x : Window d} {b : Box d} (mem : b ∈ L) (hit : oddHit x b = 1) :
    Foot.degree M x + k A b ≤ 5 := bound_size cov u.five p mem hit

private theorem row (cov : Double L) (p : Pick L A M B) (w : Nat → Nat)
    (i : Fin d) (x : Window d) :
    M i x * allAt i (fun y => occupied L y * w (h A y + 1)) x = 3 * (w (h A x) * M i x) := by
  by_cases m : M i x = 0
  · simp [m]
  obtain ⟨a,s⟩ := p.star i x m
  have t : put x i none = x := by rw [←s,put_back]
  have z := marked p m
  have q := odd_unique cov i x (p.run.stays i x m).1.1.1
  have c : emptyAt L x = 1 := by simp [emptyAt,z]
  simp only [allAt,sum4,sum3,t,c] at q
  have pos (v) : occupied L (put x i (some v)) = 1 := by
    have e : emptyAt L (put x i (some v)) = 0 := by
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
    unfold emptyAt at e
    unfold occupied
    split <;> simp_all
  have eq (v) := h_star a x v
  have ex (v) : h A (put x i (some v)) + 1 = h A x := (eq v).trans (congrArg (h A) t)
  have nil : occupied L x = 0 := by simp [occupied,z]
  simp only [allAt,sum4,sum3,t,ex,pos,nil,Nat.one_mul,Nat.zero_mul,Nat.zero_add,Nat.mul_add]
  rw [Nat.mul_comm (M i x)]; omega

theorem transfer (cov : Double L) (p : Pick L A M B) (w : Nat → Nat) :
    census 1 1 (fun x => occupied L x * (w (h A x + 1) * Foot.degree M x)) =
    3*subtotal (fun x => w (h A x) * Keep L A B x) (emptyAt L) := by
  let f (x : Window d) := occupied L x * w (h A x + 1)
  let R (i) (x) := f x * allAt i (M i) x
  let S (i) (x) := w (h A x) * M i x
  have a (i) : census 1 1 (R i) = 3*census 1 1 (S i) := by
    unfold R; rw [line_swap,←census_mul]
    exact congrArg (census 1 1) (funext (row cov p w i))
  have b := congrArg sumI (funext a)
  rw [sumI_mul,←census_sumI 1 1 R,←census_sumI 1 1 S] at b
  simpa only [R,S,f,sumI_mul,p.run.mark,Foot.degree,subtotal,Nat.mul_assoc] using b

theorem combine_paid (cov : Double L) (u : Setup L A B) (p : Pick L A M B) (w : Nat → Nat) :
    18*census 1 1 (fun x => w (h A x)) ≤ census 1 1 (fun x => occupied L x *
      (32*w (h A x) * Outer L A B x + 18*w (h A x) * Keep L A B x +
        6*w (h A x+1)*Foot.degree M x)) + census 1 1 (penalty L A B w) := by
  let X (x) := w (h A x) * active L A x
  let Z (x) := w (h A x) * Y L A x
  have payX : 9*subtotal X (emptyAt L) ≤ 7*subtotal X (occupied L) :=
    pay_local cov A (fun x => w (h A x)) (fun _ a x _ v => congrArg w (h_outside a x v)) (s:=2) u.dag
  have total : census 1 1 (fun x => w (h A x)) =
      subtotal X (emptyAt L) + subtotal X (occupied L) +
      subtotal Z (emptyAt L) + subtotal Z (occupied L) := by
    unfold subtotal
    rw [←census_add,←census_add,←census_add]
    apply congrArg (census 1 1)
    funext x
    have eq : X x + Z x = w (h A x) := by
      unfold X Z; rw [←Nat.mul_add,outside_odd,Nat.mul_one]
    unfold occupied emptyAt; split <;> omega
  let V (x) := w (h A x) * Keep L A B x
  let F (x) := occupied L x * (w (h A x + 1) * Foot.degree M x)
  let R (x) := occupied L x * (32*w (h A x) * Outer L A B x + 18*w (h A x) * Keep L A B x +
        6*w (h A x+1)*Foot.degree M x)
  have eq : census 1 1 F = 3*subtotal V (emptyAt L) := transfer cov p w
  have ptx (x) : R x + penalty L A B w x + 18*(V x * emptyAt L x) =
      32*(X x*occupied L x) + 18*(Z x*occupied L x) + 18*(Z x*emptyAt L x) + 6*F x := by
    have a := outside_odd (L:=L) (A:=A) x
    have f : Y L A x = 1-active L A x := rfl
    rcases (show active L A x = 0 ∨ active L A x = 1 by omega) with e|e <;>
      by_cases z : count L x = 0 <;> by_cases b : B x = 0 <;>
      simp [R,X,Z,V,F,Keep,Outer,penalty,occupied,emptyAt,z,b,f,e,Nat.mul_assoc] <;> omega
  have agg := congrArg (census 1 1) (funext ptx)
  simp only [census_add,census_mul] at agg
  change 18*census 1 1 (fun x => w (h A x)) ≤ census 1 1 R + census 1 1 (penalty L A B w)
  unfold subtotal at *
  omega

theorem combine (cov : Double L) (u : Setup L A) (p : Pick L A M) (w : Nat → Nat) :
    18*census 1 1 (fun x => w (h A x)) ≤ census 1 1 (fun x => occupied L x *
      (32*w (h A x) * active L A x + 18*w (h A x) * Y L A x +
        6*w (h A x+1)*Foot.degree M x)) := by
  have main := combine_paid cov u p w
  have zero : census 1 1 (penalty L A (fun _ => 0) w) = 0 := by
    change census 1 1 (d:=d) (fun _ => 0) = 0
    rw [census_const,Nat.zero_mul]
  rw [zero,Nat.add_zero] at main
  exact main

end Ternary.Active.Refine.Cascade
