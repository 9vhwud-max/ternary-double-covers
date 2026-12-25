import Ternary.AlbatrossGrid

/-! Allow a single minimum letter when the total is 154. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Spruce (Rib)

/-- Enumerate the second entry of a rib, with the first fixed. -/
def between (p q a : Nat) (f : Nat → Bool) :=
  let rest := p+2*q-a
  let lo := rest-(p+q)
  let hi := min rest (p+q)
  !Wren.upto (fun v => !f (lo+v)) (hi-lo)

theorem between_use {p q a b c : Nat} {f : Nat → Bool}
    (r : Rib p q a b c) (e : f b=true) : between p q a f=true := by
  unfold Rib at r
  let lo := p+2*q-a-(p+q)
  have t : lo≤b := by unfold lo; omega
  have w : b≤min (p+2*q-a) (p+q) := by omega
  change (!Wren.upto (fun v => !f (lo+v)) (min (p+2*q-a) (p+q)-lo))=true
  cases u : Wren.upto (fun v => !f (lo+v)) (min (p+2*q-a) (p+q)-lo) with
  | false => rfl
  | true =>
    have h := Wren.upto_use (v:=b-lo) u (by omega)
    simp only [Nat.add_sub_of_le t,e,Bool.not_true] at h
    contradiction

def strict (p : Ten) := decide (price p=46 ∨ 54≤price p) && light p

def testNext (p q a : Ten) :=
  between p.a q.a a.a fun a₁ =>
  between p.b q.b a.b fun b₁ =>
  between p.c q.c a.c fun c₁ =>
  between p.d q.d a.d fun d₁ =>
  between p.e q.e a.e fun e₁ =>
  between p.f q.f a.f fun f₁ =>
  between p.g q.g a.g fun g₁ =>
  between p.h q.h a.h fun h₁ =>
  between p.i q.i a.i fun i₁ =>
  between p.j q.j a.j fun j₁ =>
  let w : Ten := ⟨a₁,b₁,c₁,d₁,e₁,f₁,g₁,h₁,i₁,j₁⟩
  strict w && strict (rest p q a w)

def full (p q : Ten) := (candidates p q).any (testNext p q)

variable {p q a b c : Ten}

theorem Honest.tested (v : Honest a) : strict a=true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true v.at_least,v.possible⟩

theorem Join.nextActual (h : Join p q a b c) (v : Honest b) (w : Honest c) :
    testNext p q a=true := by
  have t := h.recover
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh,ri,rj⟩ := h
  unfold testNext
  refine between_use ra ?_
  refine between_use rb ?_
  refine between_use rc ?_
  refine between_use rd ?_
  refine between_use re ?_
  refine between_use rf ?_
  refine between_use rg ?_
  refine between_use rh ?_
  refine between_use ri ?_
  refine between_use rj ?_
  change (strict b && strict (rest p q a b))=true
  rw [t,v.tested,w.tested]; rfl

theorem Join.existsNext (h : Join p q a b c) (u : Honest a) (v : Honest b)
    (w : Honest c) (x : price a=46) : full p q=true :=
  List.any_eq_true.mpr ⟨a,List.mem_filter.mpr ⟨u.minimal x,h.le⟩,h.nextActual v w⟩

theorem Join.allTested (h : Join p q a b c) (u : Honest a) (v : Honest b)
    (w : Honest c) (m : price p+2*price q<162) : full p q=true := by
  have := h.total
  by_cases r : price a=46
  · exact h.existsNext u v w r
  by_cases t : price b=46
  · exact h.turn.existsNext v w u t
  have := u.at_least; have := v.at_least; have := w.at_least
  exact h.turn.turn.existsNext w u v (by omega)

end Ternary.Albatross
