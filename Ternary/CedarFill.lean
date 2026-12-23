import Ternary.CedarSweep

/-! The low rim and a complete axis sum leave four unknowns. They have independent interval bounds and a fixed sum. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

/-- r0,...,r3 count rank-four boxes missing a particular nonpivot. -/
def fill (s : Grid) (u : P4) (r0 r1 r2 r3 : Nat) : Grid :=
  (((((s.1.1.1.1.1,s.1.1.1.1.2),(s.1.1.1.2.1,s.1.1.1.2.2)),
   ((s.1.1.2.1.1,s.1.1.2.1.2),(s.1.1.2.2.1,(u.1.2.2.2-2*r3)))),
   (((s.1.2.1.1.1,s.1.2.1.1.2),(s.1.2.1.2.1,(u.2.1.2.2-2*r2))),
   ((s.1.2.2.1.1,(u.2.2.1.2-2*r1)),
   ((u.2.2.2.1-2*r0),(u.2.2.2.2-2*s.2.2.2.2.2))))),
   ((((s.2.1.1.1.1,s.2.1.1.1.2),(s.2.1.1.2.1,((u.1.1.2.2-s.1.1.1.2.2)/2))),
   ((s.2.1.2.1.1,((u.1.2.1.2-s.1.1.2.1.2)/2)),
   (((u.1.2.2.1-s.1.1.2.2.1)/2),r3))),
   (((s.2.2.1.1.1,((u.2.1.1.2-s.1.2.1.1.2)/2)),
   (((u.2.1.2.1-s.1.2.1.2.1)/2),r2)),
   ((((u.2.2.1.1-s.1.2.2.1.1)/2),r1),(r0,s.2.2.2.2.2)))))

def aggregate (u : Grid) := massRow u.1 u.2

theorem recover (s : Grid) :
    fill (rim s) (aggregate s) s.2.2.2.2.1 s.2.2.2.1.2 s.2.2.1.2.2 s.2.1.2.2.2 = s := by
  simp only [fill,rim,aggregate,massRow,add4,add,shape]
  iterate 5 all_goals apply Prod.ext
  all_goals first | rfl | (simp only [P0]; omega) | omega

def bottom (s : Grid) (u : P4) (i : Fin 5) :=
  mass4 (project (fill s u 0 0 0 0) i).1 - 16

theorem floor4 (s : Grid) (p : Actual s) :
    bottom (rim s) (aggregate s) 0 ≤ s.2.2.2.2.1 ∧
    bottom (rim s) (aggregate s) 1 ≤ s.2.2.2.1.2 ∧
    bottom (rim s) (aggregate s) 2 ≤ s.2.2.1.2.2 ∧
    bottom (rim s) (aggregate s) 3 ≤ s.2.1.2.2.2 := by
  have m := p.size
  have aux := tight p
  have g (i : Fin 5) (w : Nat) (t : mass4 (project s i).1 + w =
      mass4 (project (fill (rim s) (aggregate s) 0 0 0 0) i).1)
      (sum : mass4 (project s i).1 + mass4 (project s i).2 =
        mass4 s.1 + mass4 s.2) : bottom (rim s) (aggregate s) i ≤ w := by
    have a := aux i
    rw [widthOf,massRow,plus_size,plus_size] at a
    rw [bottom,← t]
    omega
  refine ⟨g _ _ ?_ ?_,g _ _ ?_ ?_,g _ _ ?_ ?_,g _ _ ?_ ?_⟩
  all_goals
    clear m p aux g
    simp only [project,show (0 : Fin 5).val=0 by rfl,show (1 : Fin 5).val=1 by rfl,show (2 : Fin 5).val=2 by rfl,show (3 : Fin 5).val=3 by rfl,P0,
      mass4,c40,c41,c42,c43,c44,l400,l410,l420,l430,l401,l411,l421,l431,
      fill,rim,aggregate,massRow,add4,add,shape]
    omega

def upper (x y z : Nat) := min ((x+y+z)/2) ((x+y+z)-max x (max y z))

private theorem high {x y z a b : Nat} (eq : a+(b+b)=x+y+z)
    (hx : decide (x ≤ a+b) = true) (hy : decide (y ≤ a+b) = true)
    (hz : decide (z ≤ a+b) = true) : b ≤ upper x y z := by
  have := of_decide_eq_true hx
  have := of_decide_eq_true hy
  have := of_decide_eq_true hz
  unfold upper
  omega

variable {s : Grid} {x y z : P4}

theorem roof (h : Row s.1 s.2 x y z) :
    s.2.2.2.2.1 ≤ upper x.2.2.2.1 y.2.2.2.1 z.2.2.2.1 ∧
    s.2.2.2.1.2 ≤ upper x.2.2.1.2 y.2.2.1.2 z.2.2.1.2 ∧
    s.2.2.1.2.2 ≤ upper x.2.1.2.2 y.2.1.2.2 z.2.1.2.2 ∧
    s.2.1.2.2.2 ≤ upper x.1.2.2.2 y.1.2.2.2 z.1.2.2.2 := by
  have eq := h.total
  have a := h.px
  have b := h.py
  have c := h.pz
  simp only [massRow,add4,add,shape,Prod.mk.injEq] at eq
  simp only [fits4,Xylem.fits,add4,add,shape,Bool.and_eq_true] at a b c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a7,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,⟨⟨⟨_,a11⟩,a13⟩,a14⟩⟩ := a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨b7,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,⟨⟨⟨_,b11⟩,b13⟩,b14⟩⟩ := b
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c7,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,⟨⟨⟨_,c11⟩,c13⟩,c14⟩⟩ := c
  exact ⟨high eq.2.2.2.1 a14 b14 c14,
    high eq.2.2.1.2 a13 b13 c13,
    high eq.2.1.2.2 a11 b11 c11,
    high eq.1.2.2.2 a7 b7 c7⟩

end Ternary.Cedar
