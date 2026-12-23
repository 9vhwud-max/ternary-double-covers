import Ternary.XylemBase

/-! The entire two-child test.  The residual table is determined, not
chosen a second time.  The lower bound on its point entry uses evenness. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def add (u v : P3) : P3 :=
  shape (u.1.1.1 + v.1.1.1)
    (u.1.1.2 + v.1.1.2)
    (u.1.2.1 + v.1.2.1)
    (u.1.2.2 + v.1.2.2)
    (u.2.1.1 + v.2.1.1)
    (u.2.1.2 + v.2.1.2)
    (u.2.2.1 + v.2.2.1)
    (u.2.2.2 + v.2.2.2)

def minus (u v : P3) : P3 :=
  shape (u.1.1.1 - v.1.1.1)
    (u.1.1.2 - v.1.1.2)
    (u.1.2.1 - v.1.2.1)
    (u.1.2.2 - v.1.2.2)
    (u.2.1.1 - v.2.1.1)
    (u.2.1.2 - v.2.1.2)
    (u.2.2.1 - v.2.2.1)
    (u.2.2.2 - v.2.2.2)

def fits (u v : P3) :=
  decide (u.2.2.2 ≤ v.2.2.2) &&
  decide (u.1.1.1 ≤ v.1.1.1) &&
  decide (u.1.1.2 ≤ v.1.1.2) &&
  decide (u.1.2.1 ≤ v.1.2.1) &&
  decide (u.2.1.1 ≤ v.2.1.1) &&
  decide (u.1.2.2 ≤ v.1.2.2) &&
  decide (u.2.1.2 ≤ v.2.1.2) &&
  decide (u.2.2.1 ≤ v.2.2.1)

theorem wt_add (u v) : wt (add u v) = wt u + wt v := by
  simp only [wt,add,shape,c30,c31,c32,c33]
  ac_rfl

theorem plus_comm (x y) : add x y = add y x := by
  simp only [add,shape,Nat.add_comm]

theorem plus_assoc (x y z) : add (add x y) z = add x (add y z) := by
  simp only [add,shape,Nat.add_assoc]

theorem cancel (x z) : minus (add x z) x = z := by
  simp [minus,add,shape]

theorem fits_add (x y) : fits x (add x y) = true := by
  simp [fits,add,shape]

theorem pt_add (x y) : c30 (add x y) = c30 x + c30 y := rfl

theorem pt_le {x u} (f : fits x u = true) : c30 x ≤ c30 u := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at f
  unfold c30
  exact f.1.1.1.1.1.1.2

structure Row (u v x y z : P3) : Prop where
  p : Plane x
  q : Plane y
  r : Plane z
  total : u = add (add x y) z
  px : fits x v = true
  py : fits y v = true
  pz : fits z v = true

variable {u v x y z : P3}

theorem Row.flip (h : Row u v x y z) : Row u v y x z :=
  ⟨h.q,h.p,h.r,by rw [h.total,plus_comm x y],h.py,h.px,h.pz⟩

theorem Row.back (h : Row u v x y z) : Row u v x z y :=
  ⟨h.p,h.r,h.q,by rw [h.total,plus_assoc,plus_comm y z,← plus_assoc],h.px,h.pz,h.py⟩

theorem Row.sorted (h : Row u v x y z) :
    ∃ i j k, Row u v i j k ∧ wt i ≤ wt j ∧ wt j ≤ wt k := by
  have alt : (wt x ≤ wt y ∧ wt y ≤ wt z) ∨ (wt x ≤ wt z ∧ wt z ≤ wt y) ∨
      (wt y ≤ wt x ∧ wt x ≤ wt z) ∨ (wt y ≤ wt z ∧ wt z ≤ wt x) ∨
      (wt z ≤ wt x ∧ wt x ≤ wt y) ∨ (wt z ≤ wt y ∧ wt y ≤ wt x) := by omega
  rcases alt with e|e|e|e|e|e
  · exact ⟨_,_,_,h,e⟩
  · exact ⟨_,_,_,h.back,e⟩
  · exact ⟨_,_,_,h.flip,e⟩
  · exact ⟨_,_,_,h.flip.back,e⟩
  · exact ⟨_,_,_,h.back.flip,e⟩
  · exact ⟨_,_,_,h.back.flip.back,e⟩

theorem Row.size (h : Row u v x y z) : wt u = wt x + wt y + wt z := by
  rw [h.total,wt_add,wt_add]

def dual (u v x y : P3) :=
  fits y v &&
  (let w := add x y
   fits w u && (let z := minus u w; fits z v && accepted z))

def first (u v x : P3) (s : Nat) :=
  fits x v && decide (c30 u ≤ c30 x + 4*(c30 v / 2)) &&
    (decide (26 ≤ s) || small11.any (dual u v x) ||
      (decide (24 ≤ s) && small12.any (dual u v x)))

def test3 (u v : P3) :=
  let s := wt u
  decide (33 ≤ s) && (decide (39 ≤ s) ||
    small11.any (fun x => first u v x (s-11)) ||
    (decide (36 ≤ s) && small12.any (fun x => first u v x (s-12))))

theorem Row.dual_ok (h : Row u v x y z) : dual u v x y = true := by
  simp only [dual,h.py,h.total,fits_add,cancel,h.pz,h.r.low,Bool.and_true]

theorem Row.first_ok (h : Row u v x y z) (b : wt y ≤ wt z) :
    first u v x (wt u - wt x) = true := by
  have hh : c30 u ≤ c30 x + 4*(c30 v / 2) := by
    rw [h.total,pt_add,pt_add]
    have := pt_le h.py
    have := pt_le h.pz
    have := h.q.even
    have := h.r.even
    simp only [P0] at *
    omega
  have sz := h.size
  have := h.q.floor
  simp only [first,h.px,hh,decide_true,Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases l : 26 ≤ wt u - wt x
  · exact Or.inl (Or.inl l)
  by_cases m : wt y = 11
  · exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨y,h.q.opt m,h.dual_ok⟩))
  exact Or.inr ⟨by omega,List.any_eq_true.mpr ⟨y,h.q.near (by omega),h.dual_ok⟩⟩

theorem Row.check (h : Row u v x y z) : test3 u v = true := by
  obtain ⟨i,j,k,f,b,c⟩ := h.sorted
  have sz := f.size
  have fl := f.p.floor
  have ok := f.first_ok c
  simp only [test3,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  by_cases l : 39 ≤ wt u
  · exact Or.inl (Or.inl l)
  by_cases m : wt i = 11
  · rw [m] at ok
    exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨i,f.p.opt m,ok⟩))
  have n : wt i = 12 := by omega
  rw [n] at ok
  exact Or.inr ⟨by omega,List.any_eq_true.mpr ⟨i,f.p.near n,ok⟩⟩

end Ternary.Xylem
