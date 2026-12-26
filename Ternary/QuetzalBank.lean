import Ternary.QuetzalDecode

/-! Two distinct heavy witnesses per five-set and centre. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

structure Crossing (T : α → α → Bool) where
  a : α
  b : α
  c : α
  d : α
  e : α
  bow : Bow T a b c d e

def Crossing.key (x : Crossing T) : (α → Prop) × α := (Five x.a x.b x.c x.d x.e, x.a)

noncomputable def Crossing.point (x : Crossing T) (s : Bool) :=
  witness T x.a x.b x.c x.d x.e s

theorem Crossing.large (x : Crossing T) (h : Data L T) (s : Bool) :
    4 ≤ (sectionAt L (x.point s)).length := (h.paired x.bow).1 s

theorem Crossing.recover {x y : Crossing T} (h : Data L T)
    {s t : Bool} (u : x.point s = y.point t) : x.key = y.key ∧ s = t := by
  obtain ⟨v,w,z⟩ := h.decode x.bow y.bow u
  exact ⟨Prod.ext v w,z⟩

noncomputable def bank (A : List (Crossing T)) : List (Tile α) :=
  A.flatMap fun x => [x.point false,x.point true]

theorem bank_has {A : List (Crossing T)} (g : w ∈ bank A) :
    ∃ x ∈ A, ∃ s, w = x.point s := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp g
  refine ⟨x,hx,?_⟩
  rcases List.mem_cons.mp h with e|e
  · exact ⟨false,e⟩
  · exact ⟨true,List.mem_singleton.mp e⟩

theorem bank_size (A : List (Crossing T)) : (bank A).length = 2*A.length := by
  induction A with
  | nil => rfl
  | cons x L ih => simp [bank] at ih ⊢; omega

theorem Data.fresh (h : Data L T) (A : List (Crossing T))
    (ok : (A.map Crossing.key).Nodup) : (bank A).Nodup := by
  induction A with
  | nil => simp [bank]
  | cons x L ih =>
    rw [List.map_cons, List.nodup_cons] at ok
    change (x.point false :: x.point true :: bank L).Nodup
    have n (s : Bool) : x.point s ∉ bank L := by
      intro m
      obtain ⟨y,hy,t,e⟩ := bank_has m
      exact ok.1 (List.mem_map.mpr ⟨y,hy,(Crossing.recover h e).1.symm⟩)
    have ne : x.point false ≠ x.point true := by
      intro eq
      have v := (Crossing.recover h eq).2
      contradiction
    exact List.nodup_cons.mpr ⟨fun g => (List.mem_cons.mp g).elim ne (n false),
      List.nodup_cons.mpr ⟨n true,ih ok.2⟩⟩

theorem Data.budget (h : Data L T) (A : List (Crossing T))
    (ok : (A.map Crossing.key).Nodup) :
    (bank A).Nodup ∧ (bank A).length = 2*A.length ∧
      ∀ p ∈ bank A, 4 ≤ (sectionAt L p).length := by
  refine ⟨h.fresh A ok,bank_size A,?_⟩
  intro p hp
  obtain ⟨x,_,s,rfl⟩ := bank_has hp
  exact x.large h s

end Ternary.Quetzal
