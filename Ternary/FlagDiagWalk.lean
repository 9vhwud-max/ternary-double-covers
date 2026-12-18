import Ternary.FlagWalk

/-! A repeated coordinate produces extra slack in the flag inequality.
The calculation for two distinct coordinates uses just four edge bits. -/
namespace Ternary.Chart.Cube.Flag
open Lower
variable {d : Nat} (L : List (Box d)) (b : Box d) (i j k : Fin d)

def correction (L : List (Box d)) (_b : Box d) (i j k : Fin d) (p : Nat)
    (c : Window d) : Nat :=
  (if i=j then p*(if p=10 then good L c i else good L c k) else 0) +
  (if j=k then p*(if p=10 then good L c j else good L c i) else 0) +
  (if k=i then p*(if p=10 then good L c k else good L c j) else 0)

private abbrev LocalFn := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

private def price (f : LocalFn) (p : Nat) (c : Window d) :=
  evaluate L b i j k f c + correction L b i j k p c

private theorem rotated (f : LocalFn) (hf : f=outlay ∨ f=income) (p : Nat) :
    price L b i j k f p = price L b j k i f p := by
  funext c
  unfold price
  have he : correction L b i j k p c = correction L b j k i p c := by
    unfold correction; ac_rfl
  rw [he]
  apply congrArg (· + _)
  rcases hf with rfl|rfl <;> unfold evaluate <;> simp only [outlay, income, term] <;> ac_rfl

private def charge (f : LocalFn) (p x y a c : Nat) :=
  f x x y x a x a c c + p*(if p=10 then x else y)

private def four (f : LocalFn) (p x y a c : Nat) :=
  charge f p x y a c + charge f p x a y c +
  charge f p c y a x + charge f p c a y x

private theorem bits : ∀ x y a c : Fin 2,
    four outlay 10 x.val y.val a.val c.val ≤ four income 5 x.val y.val a.val c.val := by
  decide +kernel

private def quad (f : Window d → Nat) (c : Window d) :=
  f c + f (flip b c i) + f (flip b c j) + f (flip b (flip b c i) j)

private theorem quad_avg (P Q : Nat) (f : Window d → Nat) :
    walk P Q b (quad b i j f) = 4*walk P Q b f := by
  have e : walk P Q b (fun c => f (flip b (flip b c i) j)) = walk P Q b f :=
    (walk_flip P Q b i (fun c => f (flip b c j))).trans (walk_flip P Q b j f)
  unfold quad
  simp only [walk_add, e, walk_flip]
  omega

private theorem quad_value (hne : i ≠ j) (f : LocalFn) (p : Nat) (c : Window d) :
    quad b i j (price L b i i j f p) c =
      four f p (good L c i) (good L c j) (good L (flip b c i) j) (good L (flip b c j) i) := by
  have he : flip b (flip b c j) i = flip b (flip b c i) j := flip_comm b c j i
  have he' : flip b (flip b (flip b c i) j) i = flip b c j := by
    rw [← he, flip_back]
  have hg : good L (flip b (flip b c i) j) i = good L (flip b c j) i := by
    rw [← he,good_flip]
  simp only [quad, price, evaluate, correction, hne, Ne.symm hne, ite_false, ite_true,
    Nat.add_zero, he, he', flip_back, good_flip, hg, four, charge]

private theorem equal_two (P Q : Nat) (hne : i ≠ j) :
    walk P Q b (price L b i i j outlay 10) ≤ walk P Q b (price L b i i j income 5) := by
  have h (c : Window d) : quad b i j (price L b i i j outlay 10) c ≤
      quad b i j (price L b i i j income 5) c := by
    rw [quad_value L b i j hne, quad_value L b i j hne]
    let t (w : Window d) (a : Fin d) : Fin 2 := ⟨good L w a, good_bit L w a⟩
    exact bits (t c i) (t c j) (t (flip b c i) j) (t (flip b c j) i)
  have hp := walk_mono P Q b (fun c _ => h c)
  rw [quad_avg, quad_avg] at hp
  omega

private theorem equal_three (P Q : Nat) :
    walk P Q b (price L b i i i outlay 10) ≤ walk P Q b (price L b i i i income 5) := by
  have t : ∀ x : Fin 2, outlay x x x x x x x x x + (10*x.val+10*x.val+10*x.val) ≤
      income x x x x x x x x x + (5*x.val+5*x.val+5*x.val) := by decide +kernel
  apply walk_mono
  intro c _
  simp only [price, evaluate, correction, good_flip, ite_true, ite_self]
  exact t ⟨good L c i,good_bit L c i⟩

theorem cube_diag (P Q : Nat) :
    walk P Q b (fun c => evaluate L b i j k outlay c + correction L b i j k 10 c) ≤
    walk P Q b (fun c => evaluate L b i j k income c + correction L b i j k 5 c) := by
  change walk P Q b (price L b i j k outlay 10) ≤ walk P Q b (price L b i j k income 5)
  by_cases h : i=j
  · subst j
    by_cases e : i=k
    · subst k; exact equal_three L b i P Q
    exact equal_two L b i k P Q e
  by_cases h' : j=k
  · subst k
    rw [rotated L b i j j outlay (.inl rfl), rotated L b i j j income (.inr rfl)]
    exact equal_two L b j i P Q (Ne.symm h)
  by_cases h'' : k=i
  · subst k
    rw [← rotated L b i i j outlay (.inl rfl), ← rotated L b i i j income (.inr rfl)]
    exact equal_two L b i j P Q h
  unfold price
  simpa only [correction, h, h', h'', ite_false, Nat.add_zero] using
    cube_walk L b i j k P Q

end Ternary.Chart.Cube.Flag
