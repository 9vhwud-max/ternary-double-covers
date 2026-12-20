import Ternary.OuterRich

/-! Two light odd lines through a hole in completely uncoupled
groups force a heavy grid around that hole. -/
namespace Ternary.Active.Refine.Cascade.Outer
open Lower Chart
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {i j : Fin d} {x : Window d}

def Clean (L : List (Box d)) (i j : Fin d) (x : Window d) :=
  count L x = 0 ∧ field L i x % 2 = 1 ∧ field L j x % 2 = 1 ∧
    (∀ u, count L (put x i u) ≤ 2) ∧ (∀ v, count L (put x j v) ≤ 2)

private theorem survive (n : ¬changes L i j) (p : field L i x % 2 = 1) (u) :
    field L j (put x i u) % 2 = field L j x % 2 :=
  Classical.byContradiction fun e => n ⟨x,u,p,e⟩

private theorem stable (n : ¬changes L i j) (ij : i ≠ j)
    (p : field L i x % 2 = 1) (u) :
    term L (put x i u) j % 2 = term L x j % 2 := by
  unfold term; rw [axis_put_other _ _ _ _ ij]; split
  · exact survive n p u
  rfl

private theorem rectangle
    (safe : ∀ a b, A a → ¬A b → ¬changes L a b ∧ ¬changes L b a)
    (ia : A i) (jb : ¬A j) (p : Clean L i j x) (u v : Cut) :
    (carry L (put (put x i u) j v) + carry L x) % 2 =
      (carry L (put x i u) + carry L (put x j v)) % 2 := by
  have ij : i ≠ j := fun e => jb (e ▸ ia)
  have ii := p.2.1
  have jj := p.2.2.1
  have i' := (survive (safe _ _ ia jb).2 jj v).trans ii
  have j' := (survive (safe _ _ ia jb).1 ii u).trans jj
  have z (k) :
      (term L (put (put x i u) j v) k + term L x k) % 2 =
        (term L (put x i u) k + term L (put x j v) k) % 2 := by
    by_cases ka : A k
    · have ne : j ≠ k := fun e => jb (e.symm ▸ ka)
      have n := (safe _ _ ka jb).2
      have a := stable n ne j' v
      have b := stable n ne jj v
      omega
    have ne : i ≠ k := fun e => ka (e ▸ ia)
    have n := (safe _ _ ia ka).1
    have a := stable n ne i' u
    have b := stable n ne ii u
    rw [put_comm _ i j u v ij]; omega
  have := mod_sum z
  rw [sumI_add,sumI_add] at this
  unfold carry; omega

private theorem off_two (h : Double L) (ii : field L i x % 2 = 1) (z : count L x = 0)
    (light : ∀ u, count L (put x i u) ≤ 2) {u} (hu : u ≠ axis x i) :
    count L (put x i u) = 2 := by
  have t := odd_line_mass h x i ii
  have q := light none; have := light (some 0); have := light (some 1); have := light (some 2)
  have back : count L (put x i (axis x i)) = 0 := by rw [put_back,z]
  have choices (v : Cut) : v = none ∨ v = some 0 ∨ v = some 1 ∨ v = some 2 := by
    cases v with
    | none => exact .inl rfl
    | some v => simp; omega
  simp only [allAt,sum4,sum3] at t
  rcases choices (axis x i) with e|e|e|e <;> rw [e] at back hu <;>
    rcases choices u with rfl|rfl|rfl|rfl <;> (first | contradiction | omega)

theorem cross_mod (h : Double L)
    (safe : ∀ a b, A a → ¬A b → ¬changes L a b ∧ ¬changes L b a)
    (ia : A i) (jb : ¬A j) (p : Clean L i j x)
    {u v : Cut} (hu : u ≠ axis x i) (hv : v ≠ axis x j) :
    count L (put (put x i u) j v) % 4 = 0 := by
  have := rectangle safe ia jb p u v
  have eq (c) : count L c % 4 + 2*carry L c = 2 := carry_formula h c
  have o := eq x
  have xi := eq (put x i u)
  have xj := eq (put x j v)
  have := eq (put (put x i u) j v)
  rw [p.1] at o
  rw [off_two h p.2.1 p.1 p.2.2.2.1 hu] at xi
  rw [off_two h p.2.2.1 p.1 p.2.2.2.2 hv] at xj
  omega

private theorem others (a : Cut) :
    ∃ b c v, b ≠ a ∧ c ≠ a ∧ v ≠ a ∧ ∀ g : Cut → Nat, g a + (g b + g c + g v) = sum4 g := by
  obtain ⟨b,c,v,_,_,e⟩ := arrange (fun _ => 0) a
  have nodup := Refine.unique e
  simp only [List.nodup_cons,List.mem_cons,not_or] at nodup
  exact ⟨b,c,v,Ne.symm nodup.1.1,Ne.symm nodup.1.2.1,Ne.symm nodup.1.2.2.1,e⟩

theorem cross_row (h : Double L)
    (safe : ∀ a b, A a → ¬A b → ¬changes L a b ∧ ¬changes L b a)
    (ia : A i) (jb : ¬A j) (p : Clean L i j x) {u : Cut} (hu : u ≠ axis x i) :
    2 ≤ allAt j (high L) (put x i u) := by
  have ij : i ≠ j := fun e => jb (e ▸ ia)
  obtain ⟨b,c,v,eb,ec,ev,e⟩ := others (axis x j)
  let y := put x i u
  have f : put y j (axis x j) = y := by
    unfold y; rw [put_comm _ i j u _ ij,put_back]
  have front : count L y = 2 := off_two h p.2.1 p.1 p.2.2.2.1 hu
  have bound (v) := (on_line h j y v).1
  simp only [allAt,←e,f,front] at bound
  have head := bound (axis x j)
  rw [f,front] at head
  have bb := bound b; have cc := bound c; have vv := bound v
  have marks (v) (ne : v ≠ axis x j) :
      count L (put y j v) = 0 ∨ 4 ≤ count L (put y j v) ∧ high L (put y j v) = 1 := by
    have q : count L (put y j v) % 4 = 0 := cross_mod h safe ia jb p hu ne
    unfold high; split <;> omega
  have mb := marks b eb
  have mc := marks c ec
  have mv := marks v ev
  change 2 ≤ allAt j (high L) y
  rw [allAt,←e]; omega

theorem cross_unique (h : Double L)
    (safe : ∀ a b, A a → ¬A b → ¬changes L a b ∧ ¬changes L b a)
    (ia : A i) (jb : ¬A j) (p : Clean L i j x)
    {u v : Cut} (q : Clean L i j (put (put x i u) j v)) :
    u = axis x i ∧ v = axis x j := by
  by_cases hu : u = axis x i
  · rw [hu,put_back] at q
    refine ⟨hu,?_⟩
    by_cases hv : v = axis x j
    · exact hv
    have := off_two h p.2.2.1 p.1 p.2.2.2.2 hv
    have := q.1; omega
  have zero (w) : high L (put (put x i u) j w) = 0 := by
    have a := q.2.2.2.2 w
    rw [put_twice] at a
    unfold high; split <;> omega
  have t := cross_row h safe ia jb p hu
  simp [allAt,sum4,sum3,zero] at t

theorem cross_high (h : Double L)
    (safe : ∀ a b, A a → ¬A b → ¬changes L a b ∧ ¬changes L b a)
    (ia : A i) (jb : ¬A j) (p : Clean L i j x) :
    6 ≤ allAt i (allAt j (high L)) x := by
  obtain ⟨b,c,v,eb,ec,ev,e⟩ := others (axis x i)
  have := cross_row h safe ia jb p eb
  have := cross_row h safe ia jb p ec
  have := cross_row h safe ia jb p ev
  rw [allAt,←e]; omega

end Ternary.Active.Refine.Cascade.Outer
