import Ternary.WrenGate
import Ternary.OptimalSupport

/-!
# Two small sections as a certificate
For an axis in dimension four we use two small children, then subtract
their entire tables to recover the third.  All lists count occurrences.
-/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def wt (x : P3) : Nat := c30 x + c31 x + c32 x + c33 x

def raw3 (A : List (Box 3)) : P3 :=
  shape (Joint.freq A (false,false,false,()))
    (Joint.freq A (true,false,false,()))
    (Joint.freq A (false,true,false,()))
    (Joint.freq A (true,true,false,()))
    (Joint.freq A (false,false,true,()))
    (Joint.freq A (true,false,true,()))
    (Joint.freq A (false,true,true,()))
    (Joint.freq A (true,true,true,()))

theorem raw_view (A : List (Box 3)) : raw3 A = view A := by
  simp only [raw3, view, shape, Prod.mk.injEq, Joint.Xij, Joint.C, Joint.Xi, Joint.freq]
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, ite_false]
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply congrArg (total A)
    funext x
    obtain ⟨a,b,c,_⟩ := x
    cases a <;> cases b <;> cases c <;> rfl

def small11 : List P3 := [
  shape 0 0 0 4 3 0 0 4,
  shape 0 0 3 0 0 4 0 4,
  shape 0 3 0 0 0 0 4 4]

def small12 : List P3 := [
  shape 0 0 0 0 3 3 3 3,
  shape 0 0 0 3 3 0 3 3,
  shape 0 0 0 3 3 3 0 3,
  shape 0 0 0 4 3 0 2 3,
  shape 0 0 0 4 3 1 1 3,
  shape 0 0 0 4 3 2 0 3,
  shape 0 0 0 6 3 0 0 3,
  shape 0 0 3 0 0 3 3 3,
  shape 0 0 3 0 0 4 2 3,
  shape 0 0 3 0 0 6 0 3,
  shape 0 0 3 1 0 4 1 3,
  shape 0 0 3 2 0 4 0 3,
  shape 0 0 3 3 0 0 3 3,
  shape 0 0 3 3 0 3 0 3,
  shape 0 3 0 0 0 0 6 3,
  shape 0 3 0 0 0 2 4 3,
  shape 0 3 0 0 0 3 3 3,
  shape 0 3 0 1 0 1 4 3,
  shape 0 3 0 2 0 0 4 3,
  shape 0 3 0 3 0 0 3 3,
  shape 0 3 0 3 0 3 0 3,
  shape 0 0 2 0 3 3 0 4,
  shape 0 0 2 2 3 0 1 4,
  shape 0 0 2 3 3 0 0 4,
  shape 0 0 3 0 2 2 1 4,
  shape 0 0 3 0 2 3 0 4,
  shape 0 0 3 3 2 0 0 4,
  shape 0 2 0 0 3 0 3 4,
  shape 0 2 0 2 3 1 0 4,
  shape 0 2 0 3 3 0 0 4,
  shape 0 2 3 0 0 0 3 4,
  shape 0 2 3 0 0 3 0 4,
  shape 0 2 3 1 0 2 0 4,
  shape 0 3 0 0 2 0 3 4,
  shape 0 3 0 0 2 1 2 4,
  shape 0 3 0 3 2 0 0 4,
  shape 0 3 2 0 0 0 3 4,
  shape 0 3 2 0 0 3 0 4,
  shape 0 3 2 1 0 0 2 4,
  shape 0 2 2 0 3 0 0 5,
  shape 0 2 3 0 2 0 0 5,
  shape 0 3 2 0 2 0 0 5,
  shape 2 0 0 0 0 3 4 3,
  shape 2 0 0 0 0 4 3 3,
  shape 2 0 0 3 0 0 4 3,
  shape 2 0 0 3 0 4 0 3,
  shape 2 0 0 4 0 0 3 3,
  shape 2 0 0 4 0 3 0 3,
  shape 2 0 0 0 2 2 2 4,
  shape 2 0 0 4 2 0 0 4,
  shape 2 0 2 0 0 4 0 4,
  shape 2 0 2 2 0 0 2 4,
  shape 2 2 0 0 0 0 4 4,
  shape 2 2 0 2 0 2 0 4,
  shape 6 0 0 0 0 0 0 6]

private theorem invert {u v : P3} (h : v ∈ relabel u) : u ∈ relabel v := by
  obtain ⟨⟨⟨a,b⟩,c,d⟩,⟨e,f⟩,g,z⟩ := u
  simp only [relabel,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [shape,relabel,List.mem_cons] <;> simp

private theorem complete {x : P3} (hx : accepted x = true)
    (v : c30 x + 2*c31 x + 4*c32 x + 8*c33 x = 54)
    (n : wt x = 11) : x ∈ small11 := by
  let goal := fun u => decide (u ∈ small11)
  apply of_decide_eq_true
  apply sweep_use goal x hx
  unfold wt at n
  generalize c30 x = a, c31 x = b, c32 x = c, c33 x = z at n v ⊢
  have h : ∀ a b c z : Nat, a+b+c+z = 11 → a+2*b+4*c+8*z = 54 →
      sweep a b c z goal = true := by
    intro i j k l len vol
    have hb : (i=0 ∧ j=1 ∧ k=7 ∧ l=3) ∨ (i=0 ∧ j=3 ∧ k=4 ∧ l=4) ∨
        (i=0 ∧ j=5 ∧ k=1 ∧ l=5) ∨ (i=2 ∧ j=0 ∧ k=5 ∧ l=4) ∨
        (i=2 ∧ j=2 ∧ k=2 ∧ l=5) ∨ (i=4 ∧ j=1 ∧ k=0 ∧ l=6) := by
      have he : i = 0 ∨ i = 2 ∨ i = 4 := by omega
      rcases he with rfl | rfl | rfl <;> omega
    rcases hb with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      unfold goal <;> decide +kernel
  exact h _ _ _ _ n v

structure Plane (x : P3) : Prop where
  floor : 11 ≤ wt x
  even : c30 x % 2 = 0
  low : accepted x = true
  opt : wt x = 11 → x ∈ small11
  near : wt x = 12 → x ∈ small12

theorem plane {A : List (Box 3)} (h : Double A) : Plane (raw3 A) := by
  rw [raw_view]
  have hs : wt (view A) = A.length := (sizes h).1
  refine ⟨by rw [hs]; exact cert3.sound h, empty_even h, accepted_view h,
    complete (accepted_view h) (sizes h).2, ?_⟩
  intro m
  have hit := twelve_upper h (hs.symm.trans m)
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hit
  have q : atlas.all (fun v => (relabel v).all (fun w => small12.contains w)) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp q x
    (of_decide_eq_true he)) (view A) (invert hx))

end Ternary.Xylem
