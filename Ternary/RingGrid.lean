import Ternary.RingOrder
import Ternary.RingCorners

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}

def letter (x : Window d) (b c : Box d) (i : Fin d) (a : Fin 3) : Cut :=
  if a=0 then axis x i else if a=1 then switch (axis b i) (axis x i)
    else switch (axis c i) (axis x i)

private theorem letters (s t : Side) (u : Cut) (p : isPair s = 1) (q : isPair t = 1)
    (ne : s ≠ t) (a : edge s u = 1) (z : edge t u = 1) :
    ∀ m n : Fin 3, (if m=0 then u else if m=1 then switch s u else switch t u) =
      (if n=0 then u else if n=1 then switch s u else switch t u) → m=n := by
  cases s <;> cases t <;> try contradiction
  cases u <;> decide +revert +kernel

theorem letter_inj (h : Peak L x b c) (hi : Gold L i x) (a v : Fin 3)
    (e : letter x b c i a = letter x b c i v) : a=v := by
  obtain ⟨p,q,n⟩ := h.pair.sides h.cov (step_gold hi)
  exact letters _ _ _ p q n (at_side h.pair.2.1 i) (at_side h.pair.2.2.1 i) _ _ e

def Plot (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (v : Fin 5 → Fin 3) (y : Window d) :=
  (∀ r, axis y (f r) = letter x b c (f r) (v r)) ∧
  (∀ i, (∀ r, i ≠ f r) → axis y i = axis x i)

private theorem writeWord (p : Fin d → Cut) : ∃ y : Window d, ∀ i, axis y i = p i := by
  induction d with
  | zero => exact ⟨(),fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (fun r => p r.succ)
    refine ⟨(p 0,y),?_⟩
    intro i; cases i using Fin.cases
    · rfl
    · exact hy _

theorem draw (w : Wheel L x b f) (c : Box d) (v : Fin 5 → Fin 3) :
    ∃ y, Plot x b c f v y := by
  let m := fun i => ∃ r, i = f r
  let a (i) := if g : m i then letter x b c i (v g.choose) else axis x i
  obtain ⟨y,h⟩ := writeWord a
  refine ⟨y,fun r => ?_,fun i t => ?_⟩
  · have hit : m (f r) := ⟨r,rfl⟩
    have eq : hit.choose = r := w.inj _ _ hit.choose_spec.symm
    rw [h]; simp only [a,dite_eq_left hit,eq]
  · have miss : ¬ m i := fun ⟨r,q⟩ => t r q
    rw [h];simp only [a,dite_eq_right miss]

private theorem oddAll (y : Window d) (t : Box d)
    (s : ∀ i, edge (axis t i) (axis y i) = 1) : oddHit y t = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have a : overlap y.1 t.1 % 2 = 1 := s 0
    have z : vol y.2 t.2 % 2 = 1 := ih y.2 t.2 (fun j => s j.succ)
    rw [oddHit,vol,Nat.mul_mod,a,z]

def Ink (x : Window d) (b c t : Box d) (i : Fin d) (a : Fin 3) :=
  edge (axis t i) (letter x b c i a) = 1

theorem Plot.hit {v : Fin 5 → Fin 3} (p : Plot x b c f v y)
    (m : t ∈ L) (out : ∀ i, (∀ r, i ≠ f r) → edge (axis t i) (axis x i) = 1)
    (all : ∀ r, Ink x b c t (f r) (v r)) : t ∈ atPoint L y := by
  refine Carrier.marked.mpr ⟨m,oddAll _ _ ?_⟩
  intro i
  by_cases q : ∃ r, i=f r
  · obtain ⟨r,rfl⟩ := q;rw [p.1];exact all r
  have miss (r) : i ≠ f r := fun e => q ⟨r,e⟩
  rw [p.2 i miss];exact out i miss

theorem triple4 {u a : Box d} (cov : Double L) (mt : t ∈ atPoint L y)
    (mu : u ∈ atPoint L y) (ma : a ∈ atPoint L y)
    (tu : t ≠ u) (ta : t ≠ a) (ua : u ≠ a) : 4 ≤ count L y := by
  have nz : count L y ≠ 0 := by
    rw [←point_size]; intro e;rw [List.length_eq_zero_iff.mp e] at mt;contradiction
  have ne : count L y ≠ 2 := by
    intro eq
    obtain ⟨b,c,v⟩ := two eq
    simp only [v,List.mem_cons,List.not_mem_nil,or_false] at mt mu ma
    grind
  have par : count L y % 4 + 2*carry L y = 2 := carry_formula cov _
  omega

theorem Wheel.sep (w : Wheel L x b f) (a : r ≠ s) : f r ≠ f s :=
  fun z => a (w.inj r s z)

def rot (f : Fin 5 → Fin d) (r : Fin 5) (a : Fin 5) := f (r+a)

theorem pentAssoc : ∀ i j k : Fin 5, i+j+k=i+(j+k) := by decide +kernel

theorem Wheel.spin (w : Wheel L x b f) (r : Fin 5) : Wheel L x b (rot f r) := by
  have can : ∀ k i j : Fin 5, k+i=k+j → i=j := by decide +kernel
  refine ⟨fun i j e => can r i j (w.inj _ _ e),fun i => w.gold _,?_⟩
  intro i
  unfold rot
  rw [←pentAssoc,←pentAssoc];exact w.arc _

theorem rot_rot (f : Fin 5 → Fin d) (r s : Fin 5) :
    rot (rot f r) s = rot f (r+s) := by
  funext i;unfold rot;rw [pentAssoc]

theorem fiveCases (r : Fin 5) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
