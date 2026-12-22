import Ternary.FlarePickLines

/-! Obstruction to saving in all three orientations at once. -/
namespace Ternary.FlarePick
open Lower Chart DawnMix EmberPattern
set_option maxHeartbeats 2200000
variable {α : Type} {A M : List α} {u v w : α → Side} {m : α → Nat}

def hot (A M : List α) (u v w : α → Side) (m : α → Nat) (j : I) :=
  layer A v m j + 2 = marked A m ∧
  ∀ k, k ≠ j → layer A v m k = 1 ∧ row M u v w m k = 1

theorem chooseHot (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) (b : bill M u v w m ≤ 6) (c : bill M v w u m ≤ 6)
    (a : marked A m ≤ 4) : ∃ j, hot A M u v w m j := by
  have s (j : I) : row M u v w m j % 2 = 1 ∧
      1 ≤ layer A v m j ∧ (row M u v w m j = 1 → layer A v m j = 1) := by
    have q := lines x z h j
    have := (prices y z x (turn h)).2 j
    have t := byCol A u v m x j
    have := q.2 0;have := q.2 1;have := q.2 2
    simp only [tri] at t;omega
  have t : row M u v w m 0 + row M u v w m 1 + row M u v w m 2 ≤ 6 :=
    Nat.le_trans (Nat.le_of_eq (sums M u v w m).1) b
  have l := totalLayer A v m y
  have := s 0;have := s 1;have := s 2
  simp only [tri] at l
  have e : ∃ j : I, ∀ k : I, k ≠ j → row M u v w m k = 1 := by
    by_cases r : row M u v w m 0 = 1
    · by_cases q : row M u v w m 1 = 1
      · exact ⟨2,fun k g => by rcases ((show ∀ k : I, k≠2 → k=0 ∨ k=1 by decide) k g) with rfl|rfl <;> omega⟩
      exact ⟨1,fun k g => by rcases ((show ∀ k : I, k≠1 → k=0 ∨ k=2 by decide) k g) with rfl|rfl <;> omega⟩
    exact ⟨0,fun k g => by rcases ((show ∀ k : I, k≠0 → k=1 ∨ k=2 by decide) k g) with rfl|rfl <;> omega⟩
  obtain ⟨j,f⟩ := e
  refine ⟨j,?_,fun k g => ⟨(s k).2.2 (f k g),f k g⟩⟩
  rcases ((show ∀ i:I, i=0 ∨ i=1 ∨ i=2 by decide) j) with rfl|rfl|rfl
  · have := f 1 (by decide);have := f 2 (by decide);omega
  · have := f 0 (by decide);have := f 2 (by decide);omega
  have := f 0 (by decide);have := f 1 (by decide);omega

private theorem incident {b : α} (g : b ∈ A) {i j : I} (x : om (u b) i = 1)
    (y : (v b).hit j = 0) (e : m b % 2 = 1) :
    flow A u v m i j < layer A u m i := by
  induction A with
  | nil => contradiction
  | cons c A ih =>
    have d (B : List α) : flow B u v m i j ≤ layer B u m i := by
      apply total_le;intro a _
      have F (p : Side) (k : I) : p.hit k = 0 ∨ p.hit k = 1 := by
        cases p with
        | one t | omitOne t => revert t k;decide
      have f := F (v a) j
      rcases f with w|w <;> simp [w]
    have l := d A
    have s := d [c]
    simp only [layer,flow,total_cons,total_nil] at *
    rcases List.mem_cons.mp g with rfl|g
    · simp [x,y,e] at *;omega
    have := ih g;omega

theorem force {i j : I}
    (x : wide A u) (y : wide A v) (z : wide A w) (h : fits A M u v w m)
    (a : hot A M w u v m i) (b : hot A M u v w m j)
    {c : α} (g : c ∈ A) (e : m c % 2 = 1) :
    1 ≤ om (u c) i + om (v c) j := by
  have k {p : Side} (q : size p=2) : ∃ r : I, om p r = 1 ∧ p.hit r = 0 := by
    cases p with
    | one t | omitOne t => revert t;decide
  obtain ⟨r,s,_⟩ := k (x c g)
  obtain ⟨t,f,l⟩ := k (y c g)
  by_cases u1 : r=i
  · subst r;omega
  by_cases v1 : t=j
  · subst t;omega
  have := incident (u:=u) (v:=v) g s l e
  have := (lines x z h t).2 r
  have := a.2 r u1
  have := b.2 t v1
  omega

theorem incompatible (x : wide A u) (y : wide A v) (z : wide A w)
    (h : fits A M u v w m) (a : marked A m ≤ 4) :
    7 ≤ bill M u v w m ∨ 7 ≤ bill M v w u m ∨ 7 ≤ bill M w u v m := by
  apply Classical.byContradiction;intro no
  have p : bill M u v w m ≤ 6 := by omega
  have q : bill M v w u m ≤ 6 := by omega
  have r : bill M w u v m ≤ 6 := by omega
  obtain ⟨i,f⟩ := chooseHot z x y (turn (turn h)) r p a
  obtain ⟨j,g⟩ := chooseHot x y z h p q a
  obtain ⟨k,t⟩ := chooseHot y z x (turn h) q r a
  have e : 2*marked A m ≤ layer A u m i + layer A v m j + layer A w m k := by
    unfold marked layer
    rw [←total_scale,←total_plus,←total_plus]
    apply total_le
    intro b n
    by_cases l : m b % 2 = 1
    · have := force x y z h f g n l
      have := force y z x (turn h) g t n l
      have := force z x y (turn (turn h)) t f n l
      simp only [l,Nat.mul_one];omega
    simp [show m b%2=0 by omega]
  have := f.1;have := g.1;have := t.1;omega

end Ternary.FlarePick
