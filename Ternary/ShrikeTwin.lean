import Ternary.ShrikeTicket

/-! Two light endpoints under an empty parent: either a triangle or identical lists of occurrences. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
private theorem saturated {α : Type} (E : List α) (f : α → Bool)
    (h : E.length ≤ (E.filter f).length) : E.filter f = E := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    have := List.length_filter_le f E
    cases e : f a <;> simp only [List.filter_cons,e,Bool.false_eq_true,ite_false,ite_true,
      List.length_cons] at h ⊢
    · omega
    · rw [ih (by omega)]

private theorem endpoints {s : Side} {x : Cut} (hp : isPair s=1) (h : overlap x s=1) :
    ∃ u v : Fin 3, x = some u ∧ switch s x = some v ∧
      u ≠ v ∧ u ≠ Square.away s ∧ v ≠ Square.away s ∧ s.hit (Square.away s) = 0 := by
  cases s with
  | one _ => contradiction
  | omitOne a =>
    clear hp
    cases x with
    | none => revert a; decide
    | some t => revert a t; decide

private theorem common {s : Side} {u v : Fin 3} (hp : isPair s=1)
    (hx : s.hit u = 1) (hy : s.hit v = 1) (ne : u ≠ v) :
    s = .omitOne ⟨(6-u.val-v.val)%3,by omega⟩ := by
  cases s with
  | one _ => contradiction
  | omitOne a =>
    clear hp; revert u v a; decide

private theorem two_shares (E : List (Box d)) (i : Fin d)
    (e : ∀ a ∈ E, isPair (axis a i) = 1) (u v w : Fin 3)
    (h : u ≠ v) (g : u ≠ w) (f : v ≠ w)
    (n : (sliceEdges E i u).length = 2) (m : (sliceEdges E i v).length = 2)
    (missing : ∃ a ∈ E, (axis a i).hit w = 0) (bad : E.length ≠ 3) :
    sliceEdges E i u = sliceEdges E i v ∧ prodAt (sliceEdges E i u) i = 0 := by
  have hw : (sliceEdges E i w).length < E.length := by
    apply Nat.lt_of_not_ge; intro hw
    obtain ⟨a,ha,hh⟩ := missing
    have eq : sliceEdges E i w = E := saturated E _ hw
    have hz := List.mem_filter.mp (eq.symm ▸ ha : a ∈ sliceEdges E i w)
    simp [hh] at hz
  have total : (sliceEdges E i u).length + (sliceEdges E i v).length +
      (sliceEdges E i w).length = 2*E.length := by
    have hd := deg_sum E i e
    have perm : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
        (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
        (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by decide
    rcases perm u v w h g f with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  have bu : sliceEdges E i u = E := saturated E _ (by change E.length ≤ (sliceEdges E i u).length; omega)
  have bv : sliceEdges E i v = E := saturated E _ (by change E.length ≤ (sliceEdges E i v).length; omega)
  have ha (a : Box d) (he : a ∈ E) :
      axis a i = .omitOne ⟨(6-u.val-v.val)%3,by omega⟩ := by
    apply common (e a he) _ _ h
    · exact of_decide_eq_true (List.mem_filter.mp (by rwa [bu] : a ∈ sliceEdges E i u)).2
    · exact of_decide_eq_true (List.mem_filter.mp (by rwa [bv] : a ∈ sliceEdges E i v)).2
  rw [bu,bv]
  refine ⟨rfl,?_⟩
  clear bu bv
  cases E with
  | nil => rfl
  | cons a es =>
    cases es with
    | nil => rfl
    | cons l ls =>
      cases ls with
      | nil => simp [prodAt,ha a (by simp),ha l (by simp),diff]
      | cons _ _ => rfl

theorem twins (hb : b ∈ units L c) (i : Fin d) (hp : pairDir b i = 1)
    (hn : (units L c).length = 2) (hm : (units L (flip b c i)).length = 2)
    (hz : units L (put c i none) = []) (he : good L c i = 0) :
    units L c = units L (flip b c i) ∧ prodAt (units L c) i = 0 := by
  have hx := vol_compatible (of_decide_eq_true (List.mem_filter.mp hb).2 : vol c b = 1) i
  obtain ⟨u,v,hu,hv,h,g,f,no⟩ := endpoints hp hx
  let p := put c i none
  have h0 : axis p i = none := axis_put_self c i none
  have bu : units L c = sliceEdges (edges L p i) i u := by
    rw [←child_edges L p hz i h0 u,(restored c i u hu).2]
  have bv : units L (flip b c i) = sliceEdges (edges L p i) i v := by
    rw [←child_edges L p hz i h0 v,Chart.flip,hv,child]
    unfold p; rw [put_twice]
  have hn3 : (edges L p i).length ≠ 3 := by
    intro h3; simp [good,hu,hz,show (edges L (put c i none) i).length=3 from h3] at he
  rw [bu] at hn hb ⊢
  rw [bv] at hm ⊢
  exact two_shares _ _ (edge_pair L p i) _ _ _ h g f hn hm
    ⟨b,(List.mem_filter.mp hb).1,no⟩ hn3

/-- An open corner based at a light window exposes a nonempty parent. -/
theorem exposed (h : Double L) (hb : b ∈ units L c) (hn : (units L c).length = 2)
    {i j : Fin d} (hi : pairDir b i = 1) (hj : pairDir b j = 1)
    (xi : good L c i = 0) (xj : good L c j = 0)
    (yi : good L (flip b c i) j = 1) (yj : good L (flip b c j) i = 1) :
    units L (put c i none) ≠ [] ∨ units L (put c j none) ≠ [] := by
  by_cases hx : units L (put c i none) = []
  · right; intro hy
    have a := Square.good_prod h _ _ yi
    have b1 := Square.good_prod h _ _ yj
    have u := twins hb i hi hn (Square.good_shape a).1 hx xi
    have v := twins hb j hj hn (Square.good_shape b1).1 hy xj
    rw [← u.1,v.2] at a
    contradiction
  exact Or.inl hx

end Ternary.Shrike
