import Ternary.SupportCode

/-! A computable binary span and the distance criterion. -/
namespace Ternary.SupportCode
open Lower
variable {d : Nat}

private def maskEq : (n : Nat) → DecidableEq (Mask n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => by
    letI : DecidableEq (Mask n) := maskEq n
    exact inferInstanceAs (DecidableEq (Bool × Mask n))

local instance : DecidableEq (Mask d) := maskEq d

theorem add_empty (x : Mask d) : add x (empty d) = x := by
  induction d with
  | zero => rfl
  | succ _ ih =>
    simp only [add,empty,ih]
    cases x; simp; rfl

theorem add_comm (x y : Mask d) : add x y = add y x := by
  induction d with
  | zero => rfl
  | succ _ ih =>
    rw [add,add,ih x.2 y.2]
    cases x.1 <;> cases y.1 <;> rfl

theorem add_assoc (x y z : Mask d) : add (add x y) z = add x (add y z) := by
  induction d with
  | zero => rfl
  | succ _ ih =>
    simp only [add,ih]
    cases x.1 <;> cases y.1 <;> cases z.1 <;> rfl

private def baseCode (n : Nat) : Code n where
  words := [empty n]
  unique := by simp
  base := by simp
  closed := by simp [add_empty]

private theorem expand (x : Mask d) (K : Code d) (hx : x ∉ K.words) :
    (K.words ++ K.words.map (add x)).Nodup := by
  refine List.nodup_append.mpr ⟨K.unique,mapped K.unique,?_⟩
  intro a ha b hb he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  have e := K.closed u hu a ha
  rw [he,add_comm x u,add_twice] at e
  exact hx e

private theorem expand_closed (x : Mask d) (K : Code d) :
    ∀ a ∈ K.words ++ K.words.map (add x), ∀ b ∈ K.words ++ K.words.map (add x),
      add a b ∈ K.words ++ K.words.map (add x) := by
  intro a ha b hb
  simp only [List.mem_append,List.mem_map] at ha hb ⊢
  rcases ha with ha|⟨u,hu,rfl⟩ <;> rcases hb with hb|⟨v,hv,rfl⟩
  · exact .inl (K.closed _ ha _ hb)
  · exact .inr ⟨_,K.closed _ ha _ hv, by rw [← add_assoc,add_comm x a,add_assoc]⟩
  · exact .inr ⟨_,K.closed _ hu _ hb,(add_assoc _ _ _).symm⟩
  · rw [← add_assoc _ x, add_comm _ x,add_twice]
    exact .inl (K.closed _ hu _ hv)

private def extend (x : Mask d) (K : Code d) : Code d :=
  if h : x ∈ K.words then K else
    ⟨K.words ++ K.words.map (add x),expand x K h,List.mem_append_left _ K.base,
      expand_closed x K⟩

private theorem mem_extend (x : Mask d) (K : Code d) (y : Mask d) :
    y ∈ (extend x K).words ↔ y ∈ K.words ∨ ∃ u ∈ K.words, add x u = y := by
  unfold extend
  split
  · next h =>
    exact ⟨Or.inl,fun e => by
      rcases e with e|⟨u,hu,rfl⟩
      · exact e
      · exact K.closed _ h _ hu⟩
  · simp only [List.mem_append,List.mem_map]

/-- Add generators one at a time, doubling the list exactly when
the next mask lies outside the previous code. -/
def span : List (Mask d) → Code d
  | [] => baseCode d
  | x::xs => extend x (span xs)

theorem mem_span {l : List (Mask d)} {x : Mask d} (hx : x ∈ l) : x ∈ (span l).words := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [span,mem_extend]
    rcases List.mem_cons.mp hx with rfl|h
    · exact .inr ⟨_,(span l).base,add_empty _⟩
    · exact .inl (ih h)

theorem span_le (K : Code d) {l : List (Mask d)} (h : ∀ x ∈ l, x ∈ K.words) :
    ∀ y ∈ (span l).words, y ∈ K.words := by
  induction l with
  | nil =>
    simp only [span,baseCode,List.mem_singleton]
    rintro y rfl
    exact K.base
  | cons a l ih =>
    intro y hy
    have he := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [span,mem_extend] at hy
    rcases hy with hy|⟨x,hx,rfl⟩
    · exact he _ hy
    · exact K.closed a (h a List.mem_cons_self) _ (he _ hx)

/-- Canonical code of a box list; neither repetitions nor letters affect membership. -/
def generated (L : List (Box d)) := span (L.map support)

theorem support_mem {L : List (Box d)} (b : Box d) (hb : b ∈ L) :
    support b ∈ (generated L).words :=
  mem_span (List.mem_map.mpr ⟨b,hb,rfl⟩)

def wt : {d : Nat} → Mask d → Nat
  | 0, _ => 0
  | _+1, x => (if x.1 then 1 else 0) + wt x.2

def disjoint : {d : Nat} → Mask d → Mask d → Bool
  | 0, _, _ => true
  | _+1, x, y => !(x.1 && y.1) && disjoint x.2 y.2

theorem factor_wt (x : Mask d) : factor x = 2^(d-wt x) ∧ wt x ≤ d := by
  induction d with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨e,h⟩ := ih x.2
    cases hx : x.1
    · simp [factor,wt,hx,e]
      rw [show n+1-wt x.2 = n-wt x.2+1 by omega,Nat.pow_succ,Nat.mul_comm 2]
      exact ⟨rfl,by omega⟩
    · simp only [factor,wt,hx,ite_true,e]
      rw [show n+1-(1+wt x.2) = n-wt x.2 by omega]
      exact ⟨rfl,by omega⟩

private theorem split_word (x y : Mask d) (h : inside x y = true) :
    disjoint x (add x y) = true ∧ wt x + wt (add x y) = wt y := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ _ ih =>
    rw [inside,Bool.and_eq_true] at h
    obtain ⟨e,t⟩ := ih x.2 y.2 h.2
    cases hx : x.1 <;> cases hy : y.1 <;>
      simp [disjoint,add,wt,hx,hy,e] at h ⊢ <;> omega

/-- If the strict threshold fails, some actual box support splits
into two disjoint nonzero words in the span of all supports. -/
theorem obstruction {L : List (Box d)} (h : Double L) (small : L.length ≤ 2^d) :
    ∃ b ∈ L, ∃ x ∈ (generated L).words, ∃ y ∈ (generated L).words,
      x ≠ empty d ∧ y ≠ empty d ∧ disjoint x y = true ∧
      add x y = support b ∧ wt x + wt y = wt (support b) := by
  apply Classical.byContradiction
  intro hn
  apply Nat.not_le_of_lt (double_strict (generated L) h support_mem _) small
  intro b hb x hx hi
  by_cases h0 : x = empty d
  · exact .inl h0
  right
  apply Classical.byContradiction
  intro hne
  have hy : add x (support b) ≠ empty d := by
    intro e
    have := congrArg (add x) e
    rw [add_twice,add_empty] at this
    exact hne this.symm
  have e := split_word _ _ hi
  exact hn ⟨b,hb,x,hx,_,(generated L).closed x hx _ (support_mem b hb),
    h0,hy,e.1,add_twice _ _,e.2⟩

theorem intersecting_strict {L : List (Box d)} (h : Double L)
    (hi : ∀ x ∈ (generated L).words, ∀ y ∈ (generated L).words,
      x ≠ empty d → y ≠ empty d → disjoint x y = false) : 2^d < L.length := by
  apply Nat.lt_of_not_ge
  intro hle
  obtain ⟨_,_,x,hx,y,hy,hx0,hy0,e,_⟩ := obstruction h hle
  rw [hi x hx y hy hx0 hy0] at e
  contradiction

/-- It suffices that the minimum nonzero weight exceed half the largest
weight occurring among generators, not necessarily among all codewords. -/
theorem distance_strict {L : List (Box d)} (h : Double L)
    (hd : ∀ b ∈ L, ∀ x ∈ (generated L).words, x ≠ empty d → wt (support b) < 2*wt x) :
    2^d < L.length := by
  apply Nat.lt_of_not_ge
  intro hle
  obtain ⟨b,hb,x,hx,y,hy,hx0,hy0,_,_,e⟩ := obstruction h hle
  have := hd b hb x hx hx0
  have := hd b hb y hy hy0
  omega

end Ternary.SupportCode
