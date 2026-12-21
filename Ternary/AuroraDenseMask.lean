import Ternary.AuroraDense

/-! Delete an arbitrary family of axes. A component in a letter slice
can only use undeleted vertices of one original component. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}

variable {M : Fin (n+1) → Prop} {L : List (Box (n+1))} {i : Fin (n+1)}
  {k : Nat} {one : Bool}

noncomputable def size (M : Fin d → Prop) := sumI fun j => if M j then 1 else 0

def tail (M : Fin (n+1) → Prop) (i : Fin (n+1)) := fun j => M (skip i j)

noncomputable def left (L : List (Box d)) (M : Fin d → Prop) (j l : Fin d) :=
  if M l then 0 else component L j l

structure Fit (L : List (Box d)) (M : Fin d → Prop) (k : Nat) (one : Bool) : Prop where
  limit : k ≤ 5
  cap : ∀ j, ¬ M j → sumI (left L M j) ≤ k
  unique : one = true → ∀ j l, ¬ M j → ¬ M l →
    sumI (left L M j) = 5 → sumI (left L M l) = 5 → left L M j = left L M l

theorem size_skip (m : M i) : size M = size (tail M i) + 1 := by
  unfold size tail
  rw [split _ i,ite_eq_left m,Nat.add_comm]

theorem split_left (m : M i) (L : List (Box (n+1))) (j : Fin n) :
    sumI (left L M (skip i j)) = sumI (fun l => left L M (skip i j) (skip i l)) := by
  rw [split _ i,show left L M (skip i j) i = 0 from ite_eq_left m,Nat.zero_add]

theorem compare (M : Fin (n+1) → Prop) (L : List (Box (n+1))) (i : Fin (n+1))
    (a : Fin 3) (j l : Fin n) :
    left (restrictList L i a) (tail M i) j l ≤ left L M (skip i j) (skip i l) := by
  by_cases t : M (skip i l)
  · simp [left,tail,t]
  simpa [left,tail,t] using smaller L i a j l

theorem fit_step (f : Fit L M k one) (m : M i) (a : Fin 3) :
    Fit (restrictList L i a) (tail M i) k one := by
  let R := restrictList L i a
  let N := tail M i
  have le (j) : sumI (left R N j) ≤ sumI (left L M (skip i j)) := by
    rw [split_left m];exact sumI_mono (compare M L i a j)
  refine ⟨f.limit,?_,?_⟩
  · intro j t;exact Nat.le_trans (le j) (f.cap _ t)
  intro c j l u v p q
  by_cases b : k ≤ 5
  · have hit (t) (s : ¬N t) (e : sumI (left R N t) = 5) :
        sumI (left L M (skip i t)) = 5 ∧
        left R N t = (fun y => left L M (skip i t) (skip i y)) := by
      have z : sumI (left L M (skip i t)) = 5 := Nat.le_antisymm
        (Nat.le_trans (f.cap _ s) b) (e ▸ le t)
      refine ⟨z,funext (HubBox.full_sum (compare M L i a t) ?_)⟩
      rw [←split_left m,z];exact e
    obtain ⟨x,y⟩ := hit j u p
    obtain ⟨z,w⟩ := hit l v q
    change left R N j = left R N l
    rw [y,w,f.unique c _ _ u v x z]
  exact False.elim (b f.limit)

noncomputable def exponent (M : Fin d → Prop) (b : Box d) :=
  sumI fun j => if M j then isPair (axis b j) else 0

noncomputable def cost (M : Fin d → Prop) (b : Box d) := 2^exponent M b

theorem cost_step (m : M i) (b : Box (n+1)) :
    cost M b = (1+isPair (axis b i))*cost (tail M i) (shrink b i) := by
  have e : exponent M b = isPair (axis b i) + exponent (tail M i) (shrink b i) := by
    unfold exponent tail
    rw [split _ i,ite_eq_left m]
    simp only [side]
  unfold cost;rw [e,Nat.pow_add]
  cases axis b i <;> rfl

theorem cost_split (m : M i) (L : List (Box (n+1))) :
    total L (cost M) = total (restrictList L i 0) (cost (tail M i)) +
      total (restrictList L i 1) (cost (tail M i)) +
      total (restrictList L i 2) (cost (tail M i)) := by
  simp only [restrict_total,←total_plus,←Nat.add_mul,side_mass]
  apply congrArg (total L);funext b;exact cost_step m b

end Ternary.AuroraDense
