import Ternary.CedarFill

/-! Recover the missing entries by bounded search in three independent intervals. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def someIn (l h : Nat) (f : Nat → Bool) :=
  decide (l ≤ h) && (List.range (h-l+1)).any fun k => f (k+l)

theorem in_some {f : Nat → Bool} {l h k : Nat}
    (a : l ≤ k) (b : k ≤ h) (w : f k = true) : someIn l h f = true := by
  rw [someIn,decide_eq_true (Nat.le_trans a b),Bool.true_and]
  exact List.any_eq_true.mpr ⟨k-l,List.mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel a]⟩

def Strict (w : Grid) (marks : List (Fin 5)) :=
  ∀ i ∈ marks, 67 ≤ widthOf (project w i)

def earlier (w : Grid) (marks : List (Fin 5)) :=
  marks.all (fun i => decide (67 ≤ widthOf (project w i)))

def passes (hard : Bool) (marks : List (Fin 5)) (s : Grid) (u : P4) (r : Nat) (x y z : P4) :=
  let pivot := u.2.2.2.2-2*s.2.2.2.2.2
  let l0 := bottom s u 0
  let h0 := upper x.2.2.2.1 y.2.2.2.1 z.2.2.2.1
  let l1 := bottom s u 1
  let h1 := upper x.2.2.1.2 y.2.2.1.2 z.2.2.1.2
  let l2 := bottom s u 2
  let h2 := upper x.2.1.2.2 y.2.1.2.2 z.2.1.2.2
  let l3 := bottom s u 3
  let h3 := upper x.1.2.2.2 y.1.2.2.2 z.1.2.2.2
  decide (l0 ≤ h0 ∧ l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3) &&
  decide (pivot+l0+l1+l2+l3 ≤ r ∧ r ≤ pivot+h0+h1+h2+h3) &&
  someIn l0 h0 fun a =>
  someIn l1 h1 fun b =>
  someIn l2 h2 fun c =>
    let d := r-(pivot+a+b+c)
    decide (pivot+a+b+c ≤ r ∧ l3 ≤ d ∧ d ≤ h3) &&
      earlier (fill s u a b c d) marks && survey hard (fill s u a b c d)

def charge4 (w : Grid) : Nat := c44 w.1 + c43 w.2

variable {w : Grid} {x y z : P4}

theorem passes_ok (hard : Bool) (h : Actual w) {marks} (hi : Strict w marks) (p : Row w.1 w.2 x y z) :
    passes hard marks (rim w) (aggregate w) (charge4 w) x y z = true := by
  obtain ⟨a,b,c,d⟩ := floor4 w h
  obtain ⟨e,f,g,i⟩ := roof p
  have top : (aggregate w).2.2.2.2-2*(rim w).2.2.2.2.2 = w.1.2.2.2.2 := by
    simp only [aggregate,massRow,rim,add4,add,shape,P0]; omega
  have sum : charge4 w = w.1.2.2.2.2+w.2.2.2.2.1+w.2.2.2.1.2+w.2.2.1.2.2+w.2.1.2.2.2 := by
    simp only [charge4,c44,c43,P0]
    omega
  simp only [passes,top,sum,P0]
  simp only [P0] at a b c d e f g i
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩,
    in_some a e (in_some b f (in_some c g ?_))⟩
  have good : earlier w marks = true := List.all_eq_true.mpr fun i m => decide_eq_true (hi i m)
  simp only [Nat.add_sub_cancel_left,recover,survey_ok h,good,Bool.and_true]
  exact decide_eq_true (by omega)

def link (a x y z : Nat) :=
  let u := x+y+z
  decide (a ≤ u ∧ u%2=a%2 ∧ 2*max x (max y z) ≤ a+u)

def compatible (s : Grid) (x y z : P4) :=
  link s.1.1.1.2.2 x.1.1.2.2 y.1.1.2.2 z.1.1.2.2 &&
  link s.1.1.2.1.2 x.1.2.1.2 y.1.2.1.2 z.1.2.1.2 &&
  link s.1.2.1.1.2 x.2.1.1.2 y.2.1.1.2 z.2.1.1.2 &&
  link s.1.1.2.2.1 x.1.2.2.1 y.1.2.2.1 z.1.2.2.1 &&
  link s.1.2.1.2.1 x.2.1.2.1 y.2.1.2.1 z.2.1.2.1 &&
  link s.1.2.2.1.1 x.2.2.1.1 y.2.2.1.1 z.2.2.1.1

theorem compatible_ok (p : Row w.1 w.2 x y z) :
    compatible (rim w) x y z = true := by
  have k {a b x y z : Nat} (eq : a+(b+b)=x+y+z)
      (hx : decide (x ≤ a+b) = true) (hy : decide (y ≤ a+b) = true)
      (hz : decide (z ≤ a+b) = true) : link a x y z = true := by
    have := of_decide_eq_true hx
    have := of_decide_eq_true hy
    have := of_decide_eq_true hz
    exact decide_eq_true (by omega)
  have eq := p.total
  have a := p.px
  have b := p.py
  have c := p.pz
  simp only [massRow,add4,add,shape,Prod.mk.injEq] at eq
  simp only [fits4,Xylem.fits,add4,add,shape,Bool.and_eq_true] at a b c
  obtain ⟨⟨⟨⟨_,a3⟩,a5⟩,a6⟩,⟨⟨⟨⟨⟨⟨_,a9⟩,a10⟩,a12⟩,_⟩,_⟩,_⟩⟩ := a
  obtain ⟨⟨⟨⟨_,b3⟩,b5⟩,b6⟩,⟨⟨⟨⟨⟨⟨_,b9⟩,b10⟩,b12⟩,_⟩,_⟩,_⟩⟩ := b
  obtain ⟨⟨⟨⟨_,c3⟩,c5⟩,c6⟩,⟨⟨⟨⟨⟨⟨_,c9⟩,c10⟩,c12⟩,_⟩,_⟩,_⟩⟩ := c
  simp only [compatible,rim,
    k eq.1.1.2.2 a3 b3 c3,
    k eq.1.2.1.2 a5 b5 c5,
    k eq.2.1.1.2 a9 b9 c9,
    k eq.1.2.2.1 a6 b6 c6,
    k eq.2.1.2.1 a10 b10 c10,
    k eq.2.2.1.1 a12 b12 c12,Bool.true_and]

def entry (s : Grid) (r : Nat) (x y z : P4) :=
  let t := x.2.2.2.2 + y.2.2.2.2 + z.2.2.2.2
  let m := s.2.2.2.2.2
  decide (2*m ≤ t ∧ t ≤ 2*m+r ∧ max x.2.2.2.2 (max y.2.2.2.2 z.2.2.2.2) + m ≤ t)

theorem entry_ok (p : Row w.1 w.2 x y z) : entry (rim w) (charge4 w) x y z = true := by
  have eq := p.total
  have a := p.px
  have b := p.py
  have c := p.pz
  simp only [massRow,add4,add,shape,Prod.mk.injEq] at eq
  replace eq := eq.2.2.2.2
  simp only [fits4,Xylem.fits,add4,add,shape,Bool.and_eq_true] at a b c
  have := of_decide_eq_true a.2.1.1.1.1.1.1.1
  have := of_decide_eq_true b.2.1.1.1.1.1.1.1
  have := of_decide_eq_true c.2.1.1.1.1.1.1.1
  simp only [entry,rim,charge4,c44,c43,P0]
  simp only [P0] at *
  apply decide_eq_true
  omega

end Ternary.Cedar
