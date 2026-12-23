import Ternary.CedarFocus

/-! Necessary rank-three costs from two sharp parallel slices. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def six (x : P4) : Bits := (x.1.1.2.2,x.1.2.1.2,x.2.1.1.2,x.1.2.2.1,x.2.1.2.1,x.2.2.1.1)

def le6 (p q : Bits) :=
    decide (p.1 ≤ q.1) &&
    decide (p.2.1 ≤ q.2.1) &&
    decide (p.2.2.1 ≤ q.2.2.1) &&
    decide (p.2.2.2.1 ≤ q.2.2.2.1) &&
    decide (p.2.2.2.2.1 ≤ q.2.2.2.2.1) &&
    decide (p.2.2.2.2.2 ≤ q.2.2.2.2.2)

theorem trans6 {p q r : Bits} (a : le6 p q = true) (b : le6 q r = true) :
    le6 p r = true := by
  simp only [le6,Bool.and_eq_true,decide_eq_true_eq] at *
  omega

def need (a x y : Nat) := max (max (x-a) (y-a)) ((x+y+1-a)/2)

def budget (a x y : Bits) : Bits :=
  (need a.1 x.1 y.1,
   need a.2.1 x.2.1 y.2.1,
   need a.2.2.1 x.2.2.1 y.2.2.1,
   need a.2.2.2.1 x.2.2.2.1 y.2.2.2.1,
   need a.2.2.2.2.1 x.2.2.2.2.1 y.2.2.2.2.1,
   need a.2.2.2.2.2 x.2.2.2.2.2 y.2.2.2.2.2)

def layer (k : Low) := ((items (stamp k)).map six).eraseDups

def pairLow (p q : Low) : Low :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2.1+q.2.2.1,p.2.2.2.1+q.2.2.2.1,p.2.2.2.2+q.2.2.2.2)

def restLow (p q : Low) : Low :=
  (p.1-q.1,p.2.1-q.2.1,p.2.2.1-q.2.2.1,p.2.2.2.1-q.2.2.2.1,p.2.2.2.2-q.2.2.2.2)

def allowed (u v : Low) (p q : Low) :=
  let s := pairLow p q
  let r := restLow u s
  fitsLow s u && fitsLow r v && Xylem.singles r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2

def secure (s : Grid) (rs : List Bits) :=
  let v := add4 s.1 s.2
  let u := massRow s.1 s.2
  let l := choices v
  l.all fun k => l.all fun j =>
    !allowed (low4 u) (low4 v) k j ||
      (layer k).all fun x => (layer j).all fun y =>
        rs.any fun d => le6 d (budget (six s.1) x y)

variable {s : Grid} {x y z : P4}

theorem layer_ok (h : x ∈ Aster.tables) : six x ∈ layer (low4 x) :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,items_ok h,rfl⟩)

theorem allowed_ok (h : Row s.1 s.2 x y z) :
    allowed (low4 (aggregate (rim s))) (low4 (add4 (rim s).1 (rim s).2))
      (low4 x) (low4 y) = true := by
  change allowed (low4 (massRow s.1 s.2)) (low4 (add4 s.1 s.2)) (low4 x) (low4 y) = true
  rw [h.total]
  have rem : restLow (low4 (add4 (add4 x y) z)) (pairLow (low4 x) (low4 y)) = low4 z := by
    simp only [restLow,low4,add4,add,shape,pairLow,Nat.add_sub_cancel_left]
  rw [allowed]
  simp only [rem,Bool.and_eq_true]
  exact ⟨⟨fits_low (fits4_plus (add4 x y) z),fits_low h.pz⟩,h.r.first⟩

theorem budget_ok (p : Row s.1 s.2 x y z) :
    le6 (budget (six (rim s).1) (six x) (six y)) (six s.2) = true := by
  have k {a b x y z : Nat} (eq : a+(b+b)=x+y+z)
      (hx : decide (x ≤ a+b) = true) (hy : decide (y ≤ a+b) = true) :
      decide (need a x y ≤ b) = true := by
    have := of_decide_eq_true hx
    have := of_decide_eq_true hy
    unfold need
    exact decide_eq_true (by omega)
  have eq := p.total
  have a := p.px
  have b := p.py
  simp only [massRow,add4,add,shape,Prod.mk.injEq] at eq
  simp only [fits4,Xylem.fits,add4,add,shape,Bool.and_eq_true] at a b
  obtain ⟨⟨⟨⟨_,a3⟩,a5⟩,a6⟩,⟨⟨⟨⟨⟨⟨_,a9⟩,a10⟩,a12⟩,_⟩,_⟩,_⟩⟩ := a
  obtain ⟨⟨⟨⟨_,b3⟩,b5⟩,b6⟩,⟨⟨⟨⟨⟨⟨_,b9⟩,b10⟩,b12⟩,_⟩,_⟩,_⟩⟩ := b
  simp only [le6,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨k eq.1.1.2.2 a3 b3, k eq.1.2.1.2 a5 b5⟩, k eq.2.1.1.2 a9 b9⟩, k eq.1.2.2.1 a6 b6⟩, k eq.2.1.2.1 a10 b10⟩, k eq.2.2.1.1 a12 b12⟩

theorem secure_ok {rs} (t : secure (rim s) rs = true)
    (h : Present s.1 s.2) (m : widthOf s = 67) :
    ∃ d ∈ rs, le6 d (six s.2) = true := by
  obtain ⟨x,a,y,b,z,r⟩ := h.small (Nat.le_of_eq m)
  have k : low4 x ∈ choices (add4 (rim s).1 (rim s).2) := by
    have v := choices_ok a r.px
    exact v
  have j : low4 y ∈ choices (add4 (rim s).1 (rim s).2) := by
    have v := choices_ok b r.py
    exact v
  unfold secure at t
  have g := List.all_eq_true.mp (List.all_eq_true.mp t _ k) _ j
  have f := allowed_ok (s := s) r
  unfold aggregate at f
  simp only [f,Bool.not_true,Bool.false_or] at g
  obtain ⟨d,hd,hu⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp g _ (layer_ok a)) _ (layer_ok b))
  exact ⟨d,hd,trans6 hu (budget_ok r)⟩

end Ternary.Cedar
