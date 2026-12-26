import Ternary.CormorantCommon

namespace Ternary.Cormorant
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {n b r q : Nat} {G H : List (List α)} {x y : List α} {s : α}

/-! Read the labels of actual omissions and test their joint support. -/

section
theorem reaches (w : Rows q G) (hq : 0<q) (hs : s ∈ G.flatten) :
    ∃ t ∈ paths G, s ∈ t := by
  induction G with
  | nil => simp at hs
  | cons x G ih =>
    rw [List.flatten_cons,List.mem_append] at hs
    rcases hs with h|h
    · obtain ⟨t,ht⟩ := row_alive w.cons.2 hq
      exact ⟨s::t,prepend h ht,by simp⟩
    obtain ⟨t,ht,m⟩ := ih w.cons.2 h
    have := w.cons.1
    cases x with
    | nil => simp at this; omega
    | cons a l => exact ⟨a::t,prepend (by simp) ht,List.mem_cons_of_mem a m⟩

theorem determined (nd : G.flatten.Nodup) (hx : x ∈ paths G) (hy : y ∈ paths G)
    (le : x ⊆ y) : x=y := by
  induction G generalizing x y with
  | nil => simp [paths] at hx hy; exact hx.trans hy.symm
  | cons l G ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := paths_cons.mp hx
    obtain ⟨b,hb,v,hv,rfl⟩ := paths_cons.mp hy
    have out : ∀ t ∈ paths G, a ∉ t := by
      intro t ht he
      exact head_sep nd ha (paths_axes ht he) rfl
    have eq := (List.mem_cons.mp (le (by simp : a ∈ a::u))).resolve_right (out v hv)
    subst b
    rw [List.flatten_cons,List.nodup_append] at nd
    refine congrArg (a::·) (ih nd.2.1 hu hv ?_)
    intro e he
    exact (List.mem_cons.mp (le (List.mem_cons_of_mem _ he))).resolve_left
      (fun h => out u hu (h ▸ he))

open Plover Heron

variable {d : Nat} {L : List (Box d)} {c : Window d} {I : List (Fin d)}
  {b : Box d} {A : List (List (Fin d))}

/-- A mark of a nearby window that misses every listed letter. -/
def Miss (c : Window d) (I : List (Fin d)) (b : Box d) :=
  (∃ v, shares I c v ∧ vol v b=1) ∧
    ∀ i ∈ I, axis c i=some (omission (axis b i)) ∧ isPair (axis b i)=1

def Conflict (L : List (Box d)) (c : Window d) (I : List (Fin d)) :=
  ∃ b ∈ L, Miss c I b

def Face (y : Window d) (i : Fin d) : Fin 3 := (axis y i).getD 0

theorem pair_cut (a : Side) (z : Fin 3) (p : isPair a=1) :
    overlap (some z) a=1 ↔ omission a ≠ z := by
  cases a with
  | one _ => contradiction
  | omitOne u => clear p; revert u z; decide

theorem Miss.labels (m : Miss c I b) (hb : b ∈ L)
    (u : Uniform L A.flatten c A.flatten) (sub : I ⊆ A.flatten)
    {i : Fin d} (hi : i ∈ A.flatten) :
    omission (axis b i)=Face c i ↔ i ∈ I := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro h
    obtain ⟨v,hv,p⟩ := m.1
    have hi' := vol_compatible p i
    rw [hv i h] at hi'
    have pa := u v (hv.restrict sub) b (recorded hb p) i hi
    unfold Face at he
    cases hs : axis c i with
    | none =>
      rw [hs] at hi'
      revert pa hi'
      cases axis b i with
      | one _ => simp [isPair]
      | omitOne a => revert a; decide
    | some z =>
      rw [hs] at hi' he
      exact (pair_cut _ _ pa).mp hi' he
  · intro h
    simp [Face,(m.2 i h).1]

def toRow (z : Fin d → Fin 3) : Row := fun k =>
  if h : k<d then z ⟨k,h⟩ else 0

theorem row_read (z : Fin d → Fin 3) (i : Fin d) : toRow z i.val=z i := by
  simp [toRow,i.isLt]

theorem Miss.paid (m : Miss c I b) (hb : b ∈ L)
    (u : Uniform L A.flatten c A.flatten) (sub : I ⊆ A.flatten)
    {z : Fin d → Fin 3} (hz : ∀ i ∈ A.flatten, omission (axis b i)≠z i) :
    b ∈ units L (stamp A.flatten c (toRow z)) := by
  obtain ⟨v,hv,p⟩ := m.1
  have hv' := hv.restrict sub
  apply recorded hb
  apply carry_mark (hv'.symm.trans (stamp_shares A.flatten c (toRow z))) p
  intro i hi
  rw [read_stamp,ite_eq_left hi,row_read,pair_cut _ _ (u v hv' b (recorded hb p) i hi)]
  exact hz i hi
end

/-! The actual list supplies exponentially many distinct simultaneous marks. -/

section
open Plover Heron

variable {d : Nat} {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}

/-- The distinct patterns cannot be supplied by one and the same box. -/
theorem injection (w : Rows q A) (nd : A.flatten.Nodup)
    (u : Uniform L A.flatten c A.flatten)
    (g : List (Fin d) → Box d)
    (f : ∀ t ∈ paths A, g t ∈ L ∧ Miss c t (g t))
    (size : A.length=r) (big : breadth r≤q) :
    ∃ z : Fin d → Fin 3, ∃ D : List (Box d),
      D ⊆ units L (stamp A.flatten c (toRow z)) ∧ D.Nodup ∧ D.length=2^r := by
  let ink : Ink (Fin d) := fun t i => omission (axis (g t) i)
  have v : Valid A (Face c) ink := fun t ht i hi =>
    (f t ht).2.labels (f t ht).1 u (paths_axes ht) hi
  obtain ⟨z,D,dp,dn,dl,dz⟩ := (doubling w nd v size big).block
  refine ⟨z,D.map g,?_,distinct D g dn ?_,by rw [List.length_map,dl]⟩
  · intro B hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    exact (f t (dp ht)).2.paid (f t (dp ht)).1 u (paths_axes (dp ht)) (dz _ ht)
  · intro t ht m hm eq
    apply determined nd (dp ht) (dp hm)
    intro i hi
    have hi' := paths_axes (dp ht) hi
    apply (v m (dp hm) i hi').mp
    change omission (axis (g m) i)=_
    rw [←eq]
    exact (v t (dp ht) i hi').mpr hi

theorem force (w : Rows q A) (nd : A.flatten.Nodup)
    (u : Uniform L A.flatten c A.flatten)
    (f : ∀ t ∈ paths A, Conflict L c t)
    (size : A.length=r) (big : breadth r≤q) :
    ∃ v, shares A.flatten c v ∧ 2^r ≤ countAt L v := by
  classical
  obtain ⟨t,ht⟩ := row_alive w (Nat.lt_of_lt_of_le (breadth_pos r) big)
  obtain ⟨b,_⟩ := f t ht
  let g (s : List (Fin d)) := if h : s ∈ paths A then Classical.choose (f s h) else b
  have pay (s : List (Fin d)) (hs : s ∈ paths A) : g s ∈ L ∧ Miss c s (g s) := by
    unfold g
    rw [dite_eq_left hs]
    exact Classical.choose_spec (f s hs)
  obtain ⟨z,D,dp,dn,dl⟩ := injection w nd u g pay size big
  exact ⟨_,stamp_shares A.flatten c (toRow z),dl ▸ dn.length_le_of_subset dp⟩

theorem clean_force (w : Rows q A) (nd : A.flatten.Nodup)
    (u : ∀ i ∈ A.flatten, Clean L A.flatten c i)
    (f : ∀ t ∈ paths A, Conflict L c t)
    (size : A.length=r) (big : breadth r≤q) :
    ∃ v, shares A.flatten c v ∧ 2^r ≤ countAt L v := by
  apply force w nd _ f size big
  intro v hv b hb i hi
  exact all_pair L A.flatten c v hv b hb i ((core_iff L A.flatten c i).mpr ⟨hi,u i hi⟩)
end

end Ternary.Cormorant
