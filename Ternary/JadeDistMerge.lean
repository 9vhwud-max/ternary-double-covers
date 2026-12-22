import Ternary.JadeDistLocal

/-! Live distance-one neighbours in a tight cover form a matching. -/
namespace Ternary.JadeDist
open DawnMix Beacon Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2700000
variable {d : Nat} {b c a : Box d} {A M : List (Box d)}

private theorem front {L : List (Box d)} (h : b ∈ L) :
    ∃ R, L.Perm (b::R) := by
  obtain ⟨R,S,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨_,List.perm_middle⟩

private theorem two {L : List (Box d)} (h : b ∈ L) (k : c ∈ L) (n : b ≠ c) :
    ∃ R, L.Perm (b::c::R) := by
  obtain ⟨R,p⟩ := front h
  have : c ∈ R := (List.mem_cons.mp (p.mem_iff.mp k)).resolve_left (Ne.symm n)
  obtain ⟨S,q⟩ := front this
  exact ⟨S,p.trans (q.cons b)⟩

private theorem perm {L R : List (Box d)} (h : L.Perm R) (x : Point d) :
    tally L x = tally R x := by
  induction h with
  | nil => rfl
  | cons b p ih => exact congrArg (hit b x + ·) ih
  | swap b c L => exact Nat.add_left_comm _ _ _
  | trans p q i j => exact i.trans j

private theorem simple {L : List (Box d)} (h : ∀ b R, ¬L.Perm (b::b::R)) :
    L.Nodup := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.nodup_cons]
    constructor
    · intro u;obtain ⟨R,p⟩ := front u
      exact h b R (p.cons b)
    apply ih;intro a R p
    exact h a (b::R) ((p.cons b).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a)))

private theorem disjoint (h : Mixed A M) (u : b ∈ A) (v : c ∈ M) : ¬Touch b c := by
  obtain ⟨R,p⟩ := front u
  obtain ⟨S,q⟩ := front v
  rintro ⟨x,e,f⟩
  have w := h x
  rw [perm p,perm q] at w
  change hit b x + tally R x + 2*(hit c x + tally S x) = 2 at w
  omega

theorem unique (h : Optimal A M) : (A++M).Nodup := by
  rw [List.nodup_append]
  refine ⟨simple ?_,simple ?_,?_⟩
  · intro b R p
    have u := h.2 R (b::M) (by
      intro x;have e := h.1 x;rw [perm p] at e
      change hit b x + (hit b x + tally R x) + 2*tally M x = 2 at e
      change tally R x + 2*(hit b x + tally M x) = 2;omega)
    have := p.length_eq
    simp only [List.length_cons] at *
    omega
  · intro b R p
    obtain ⟨x,v⟩ := inside b
    have u := h.1 x;rw [perm p] at u
    change tally A x + 2*(hit b x + (hit b x + tally R x)) = 2 at u
    omega
  · intro b u c v e
    subst c
    obtain ⟨x,w⟩ := inside b
    exact disjoint h.1 u v ⟨x,w,w⟩

private theorem maskEdge (h : Optimal A M) (e : Edge b c) (u : b ∈ M) (v : c ∈ M) :
    False := by
  obtain ⟨R,p⟩ := two u v (distinct e)
  have q (x) : tally A x + 2*(hit b x + (hit c x + tally R x)) = 2 := by
    have z := h.1 x;rw [perm p] at z;exact z
  have n : ¬ Touch b c := by
    rintro ⟨x,a,l⟩; have := q x; omega
  obtain ⟨a,w⟩ := merge e n
  have z := h.2 A (a::R) (by
    intro x;change tally A x + 2*(hit a x + tally R x)=2
    have := q x;have := w x;omega)
  have := p.length_eq;simp only [List.length_cons] at *
  omega

private theorem cross (h : Tight A M) (e : Edge b c) (u : b ∈ A) (v : c ∈ M) :
    False := by
  obtain ⟨R,p⟩ := front u
  obtain ⟨S,q⟩ := front v
  obtain ⟨a,w⟩ := merge e (disjoint h.1.1 u v)
  have := p.length_eq;have := q.length_eq
  have z := h.2 (a::c::R) S (by
    intro x;have m := h.1.1 x;rw [perm p,perm q] at m
    change hit b x + tally R x + 2*(hit c x + tally S x) = 2 at m
    change hit a x + (hit c x + tally R x) + 2*tally S x = 2
    have := w x;omega) (by simp only [List.length_cons] at *;omega)
  simp only [List.length_cons] at *
  omega

theorem reverse (e : Edge b c) : Edge c b := by
  have k : dist b c = dist c b := by
    unfold dist
    apply congrArg Chart.sumI;funext i
    simp only [eq_comm]
  have m : jointSize b c = jointSize c b := by
    unfold jointSize; apply congrArg (Lower.census 1 1)
    funext x;exact Nat.mul_comm _ _
  unfold Edge at *
  rw [←k,←m];exact e

theorem ordinary (h : Tight A M) (u : b ∈ A++M) (v : c ∈ A++M) (e : Edge b c) :
    b ∈ A ∧ c ∈ A ∧ Touch b c := by
  rcases List.mem_append.mp u with i|i <;> rcases List.mem_append.mp v with j|j
  · refine ⟨i,j,?_⟩
    apply Classical.byContradiction;intro n
    obtain ⟨R,p⟩ := two i j (distinct e)
    obtain ⟨a,w⟩ := merge e n
    have z := h.1.2 (a::R) M (by
      intro x;have m := h.1.1 x;rw [perm p] at m
      change hit b x + (hit c x + tally R x) + 2*tally M x = 2 at m
      change hit a x + tally R x + 2*tally M x = 2
      have := w x;omega)
    have := p.length_eq
    simp only [List.length_cons] at *
    omega
  · exact False.elim (cross h e i j)
  · exact False.elim (cross h (reverse e) j i)
  · exact False.elim (maskEdge h.1 e i j)

theorem matching (h : Tight A M) (u : b ∈ A++M) (v : c ∈ A++M) (w : a ∈ A++M)
    (e : Edge b c) (f : Edge b a) : c = a := by
  apply Classical.byContradiction;intro n
  obtain ⟨i,j,r⟩ := ordinary h u v e
  obtain ⟨_,l,s⟩ := ordinary h u w f
  obtain ⟨R,p⟩ := two i j (distinct e)
  have : a ∈ R := (List.mem_cons.mp ((List.mem_cons.mp (p.mem_iff.mp l)).resolve_left
      (Ne.symm (distinct f)))).resolve_left (Ne.symm n)
  obtain ⟨S,q⟩ := front this
  have g := p.trans ((q.cons c).cons b)
  have eq (x) : hit b x + (hit c x + (hit a x + tally S x)) + 2*tally M x = 2 := by
    have z := h.1.1 x; rw [perm g] at z;exact z
  have k : ¬Triple b c a := by
    rintro ⟨x,eb,ec,ea⟩;have := eq x;omega
  obtain ⟨m,t,price⟩ := compress e f r s k
  have := g.length_eq
  have law (x) : 2*hit b x + m.val*hit t x + tally S x + 2*tally M x = 2 := by
    have := eq x;have := price x;omega
  rcases (show m.val=0 ∨ m.val=1 ∨ m.val=2 by omega) with z|z|z
  · have := h.1.2 S (b::M) (by
      intro x;change tally S x + 2*(hit b x + tally M x)=2
      have := law x;rw [z] at this;omega)
    simp only [List.length_cons] at *;omega
  · have := h.1.2 (t::S) (b::M) (by
      intro x;change hit t x + tally S x + 2*(hit b x + tally M x)=2
      have := law x;rw [z] at this;omega)
    simp only [List.length_cons] at *;omega
  · have := h.1.2 S (t::b::M) (by
      intro x;change tally S x + 2*(hit t x + (hit b x + tally M x))=2
      have := law x;rw [z] at this;omega)
    simp only [List.length_cons] at *;omega

end Ternary.JadeDist
