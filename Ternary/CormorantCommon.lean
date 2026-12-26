import Ternary.CormorantPalette

namespace Ternary.Cormorant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {n b r q : Nat} {G H : List (List α)} {x y : List α} {s : α}

/-! Match two leading entries and preserve all labels on the tail. -/

section
/-- A sufficient row size for doubling r times. -/
def breadth : Nat → Nat
  | 0 => 1
  | k+1 =>
    let w := thinning 9 (breadth k) k
    max w (2*4^(w^k*(w*k)))

theorem breadth_pos (k : Nat) : 0 < breadth k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [breadth]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      (Nat.le_max_right _ _)

abbrev Ink (α : Type) := List α → α → Fin 3

def paints := List.finRange 3

theorem painted (i : Fin 3) : i ∈ paints := (by decide : ∀ j : Fin 3, j ∈ paints) i

theorem spare (i j : Fin 3) : ∃ a : Fin 3, a≠i ∧ j≠a :=
  (by decide : ∀ x y : Fin 3, ∃ a : Fin 3, a≠x ∧ y≠a) i j

theorem row_alive (w : Rows n G) (p : 0<n) : ∃ t, t ∈ paths G := by
  induction G with
  | nil => exact ⟨[],by simp [paths]⟩
  | cons x G ih =>
    obtain ⟨t,ht⟩ := ih w.cons.2
    have := w.cons.1
    cases x with
    | nil => simp at this; omega
    | cons a l => exact ⟨a::t,prepend (by simp) ht⟩

theorem choose_twins (f : Ink α) (K : List (List α))
    (nd : x.Nodup) (w : Rows b K)
    (h : 2*4^(b^K.length*(b*K.length)) ≤ x.length) :
    ∃ i ∈ x, ∃ j ∈ x, i≠j ∧ ∀ t ∈ paths K, ∀ a ∈ K.flatten,
        f (i::t) a = f (j::t) a := by
  have e : 2*(paints.length+1)^(product (paths K) K.flatten).length ≤ x.length := by
    rw [product_size,w.vol,w.size]
    exact h
  obtain ⟨v,vs,vl,vf⟩ := table paints (fun i p => f (i::p.1) p.2)
    (product (paths K) K.flatten) (fun _ _ => painted _) (by decide) e
  have vn := nd.sublist vs
  match v with
  | [] => simp at vl
  | [_] => simp at vl
  | i::j::l =>
    have ne : i≠j := by
      intro eq
      exact (List.nodup_cons.mp vn).1 (by simp [eq])
    exact ⟨i,vs.subset (by simp),j,vs.subset (by simp),ne,fun t ht a ha =>
      vf i (by simp) j (by simp) (t,a) ((product_mem _ _ _ _).mpr ⟨ht,ha⟩)⟩

structure Twins (x : List α) (G H : List (List α)) (y : α → Fin 3)
    (f : Ink α) (i j : α) (a b : Fin 3) : Prop where
  sub : Thin H G
  first : i ∈ x
  second : j ∈ x
  apart : i≠j
  ai : a≠y i
  bj : b≠y j
  crossI : ∀ t ∈ paths H, f (j::t) i ≠ a
  crossJ : ∀ t ∈ paths H, f (i::t) j ≠ b
  table_eq : ∀ t ∈ paths H, ∀ l ∈ H.flatten, f (i::t) l = f (j::t) l

theorem pairs (v : Fin 3 × Fin 3) : v ∈ product paints paints :=
  (product_mem _ _ _ _).mpr ⟨painted _,painted _⟩

theorem synchronized (f : Ink α) (y : α → Fin 3) (nd : x.Nodup)
    (w : Rows q (x::G)) (h : breadth (G.length+1) ≤ q) :
    ∃ H i j a b, Rows (breadth G.length) H ∧ Twins x G H y f i j a b := by
  let k := G.length
  let width := thinning 9 (breadth k) k
  have e : max width (2*4^(width^k*(width*k)))≤q := h
  obtain ⟨K,thin,wk⟩ := thin_rows w.cons.2 (Nat.le_trans (Nat.le_max_left _ _) e)
  have lim : 2*4^(width^K.length*(width*K.length))≤x.length := by
    rw [thin.size,w.cons.1]
    exact Nat.le_trans (Nat.le_max_right _ _) e
  obtain ⟨i,hi,j,hj,ne,same⟩ := choose_twins f K nd wk lim
  have need : thinning (product paints paints).length (breadth k) k≤width := by
    rw [product_size,show paints.length=3 by decide]
    exact Nat.le_refl _
  obtain ⟨H,sub,wh,eq⟩ := unicolor (product paints paints)
    (fun t => (f (j::t) i,f (i::t) j)) (fun _ => pairs _) (breadth_pos k) wk thin.size need
  obtain ⟨s,hs⟩ := row_alive wh (breadth_pos k)
  obtain ⟨a,ai,ja⟩ := spare (y i) (f (j::s) i)
  obtain ⟨b,bj,ib⟩ := spare (y j) (f (i::s) j)
  refine ⟨H,i,j,a,b,wh,sub.trans thin,hi,hj,ne,ai,bj,?_,?_,?_⟩
  · intro t ht
    rw [(Prod.mk.inj (eq t ht s hs)).1]
    exact ja
  · intro t ht
    rw [(Prod.mk.inj (eq t ht s hs)).2]
    exact ib
  · exact fun t ht l hl => same t (sub.choices ht) l (sub.axes.subset hl)
end

/-! Doubling compatible transversals along a thinned grid. -/

section
def Valid (G : List (List α)) (base : α → Fin 3) (f : Ink α) :=
  ∀ t ∈ paths G, ∀ l ∈ G.flatten, f t l=base l ↔ l ∈ t

structure Common (G : List (List α)) (f : Ink α) (r : Nat) : Prop where
  block : ∃ z : α → Fin 3, ∃ D : List (List α), D ⊆ paths G ∧ D.Nodup ∧ D.length=2^r ∧
    ∀ t ∈ D, ∀ l ∈ G.flatten, f t l ≠ z l

theorem distinct (xs : List α) (g : α → β) (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, g a=g b → a=b) : (xs.map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih ht (fun x hx y hy => inj x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy))⟩
    intro h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    exact hn ((inj b (List.mem_cons_of_mem _ hb) a (by simp) e) ▸ hb)

theorem distinct_twice (D : List (List α)) (nd : D.Nodup) (i j : α) (ne : i≠j) :
    ((D.map (i::·)) ++ (D.map (j::·))).Nodup := by
  rw [List.nodup_append]
  refine ⟨distinct _ _ nd (fun _ _ _ _ e => (List.cons.inj e).2),
    distinct _ _ nd (fun _ _ _ _ e => (List.cons.inj e).2),?_⟩
  intro t ht u hu h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
  exact ne (List.cons.inj h).1

theorem head_sep (nd : (x::G).flatten.Nodup) (hi : s ∈ x) {l : α}
    (hl : l ∈ G.flatten) : s≠l := by
  rw [List.flatten_cons,List.nodup_append] at nd
  exact nd.2.2 _ hi _ hl

section
variable {f : Ink α} {base : α → Fin 3} {i j : α} {a b' : Fin 3}

theorem Twins.valid (p : Twins x G H base f i j a b')
    (nd : (x::G).flatten.Nodup) (v : Valid (x::G) base f) :
    Valid H base (fun t => f (i::t)) := by
  intro t ht l hl
  have hg := p.sub.axes.subset hl
  have e := v _ (prepend p.first (p.sub.choices ht)) l
    (by rw [List.flatten_cons]; exact List.mem_append_right _ hg)
  simp only [List.mem_cons,Ne.symm (head_sep nd p.first hg),false_or] at e
  exact e

theorem Twins.extend [DecidableEq α] (p : Twins x G H base f i j a b')
    (_nd : (x::G).flatten.Nodup) (v : Valid (x::G) base f)
    (z : α → Fin 3) (t : List α) (ht : t ∈ paths H)
    (ok : ∀ l ∈ H.flatten, f (i::t) l ≠ z l) (l : α) (hl : l ∈ (x::G).flatten) :
    let u := if l=i then a else if l=j then b' else if l ∈ H.flatten then z l else base l
    f (i::t) l ≠ u ∧ f (j::t) l ≠ u := by
  have vi := v _ (prepend p.first (p.sub.choices ht)) l hl
  have vj := v _ (prepend p.second (p.sub.choices ht)) l hl
  dsimp only
  by_cases hi : l=i
  · subst l
    rw [ite_eq_left rfl,vi.mpr (by simp)]
    exact ⟨Ne.symm p.ai,p.crossI t ht⟩
  rw [ite_eq_right hi]
  by_cases hj : l=j
  · subst l
    rw [ite_eq_left rfl,vj.mpr (by simp)]
    exact ⟨p.crossJ t ht,Ne.symm p.bj⟩
  rw [ite_eq_right hj]
  by_cases hh : l ∈ H.flatten
  · rw [ite_eq_left hh,← p.table_eq t ht l hh]
    exact ⟨ok l hh,ok l hh⟩
  · rw [ite_eq_right hh]
    have ht' : l ∉ t := fun he => hh (paths_axes ht he)
    exact ⟨fun e => (List.mem_cons.mp (vi.mp e)).elim hi ht',
      fun e => (List.mem_cons.mp (vj.mp e)).elim hj ht'⟩

theorem Twins.twice (p : Twins x G H base f i j a b')
    (nd : (x::G).flatten.Nodup) (v : Valid (x::G) base f)
    (c : Common H (fun t => f (i::t)) r) : Common (x::G) f (r+1) := by
  classical
  obtain ⟨z,D,dp,dn,dl,dz⟩ := c.block
  let z' (l : α) := if l=i then a else if l=j then b' else if l ∈ H.flatten then z l else base l
  refine ⟨z',D.map (i::·) ++ D.map (j::·),?_,distinct_twice D dn i j p.apart,?_,?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hi|hj
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
      exact prepend p.first (p.sub.choices (dp ht))
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      exact prepend p.second (p.sub.choices (dp ht))
  · rw [List.length_append,List.length_map,List.length_map,dl,Nat.pow_succ,Nat.mul_two]
  · intro u hu l hl
    rcases List.mem_append.mp hu with hi|hj
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
      exact (p.extend nd v z t (dp ht) (dz t ht) l hl).1
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      exact (p.extend nd v z t (dp ht) (dz t ht) l hl).2

theorem doubling (w : Rows q G) (nd : G.flatten.Nodup)
    (v : Valid G base f) (size : G.length=r) (big : breadth r ≤ q) :
    Common G f r := by
  induction r generalizing G f q with
  | zero =>
    have hg := List.eq_nil_of_length_eq_zero size
    subst G
    refine ⟨base,[[]],by simp [paths],by simp,by simp,?_⟩
    simp
  | succ r ih =>
    match G with
    | [] => simp at size
    | x::G =>
      have h : G.length=r := Nat.succ.inj size
      subst r
      have n := nd
      rw [List.flatten_cons,List.nodup_append] at n
      obtain ⟨H,i,j,a,b,u,p⟩ := synchronized f base n.1 w big
      exact p.twice nd v (ih u (n.2.1.sublist p.sub.axes) (p.valid nd v)
        p.sub.size (Nat.le_refl _))

end
end

end Ternary.Cormorant
