import Ternary.RigidDefs

/-! A small support-profile search. Choose a direction on which two slices
are optimal three-covers.  On either of those slices the three single-pair
boxes must point along one axis and the four two-pair boxes along its
complement. We retain only the corresponding necessary tests on the other
directions. -/
namespace Ternary.Support

def star1 : P3 := (((0,3),(0,0)),((0,0),(4,4)))
def star2 : P3 := (((0,0),(3,0)),((0,4),(0,4)))
def star3 : P3 := (((0,0),(0,4)),((3,0),(0,4)))

def row (x : P3) : Prop :=
  c30 x + 2*c31 x + 4*c32 x + 8*c33 x = 54 ∧
  11 ≤ size3 x ∧ 54 ≤ 9*c30 x + 10*c31 x + 6*c32 x ∧
  6 ≤ 3*c30 x + 2*c31 x ∧ rigidP x

def admissible (a b : P3) : Prop :=
  ∃ x y z, row x ∧ row y ∧ row z ∧ flags3 a b x y z

def loose (x : P4) : Prop :=
  c40 x + 2*c41 x + 4*c42 x + 8*c43 x + 16*c44 x = 162 ∧
  c40 x + c41 x + c42 x + c43 x + c44 x = 21 ∧
  162 ≤ 9*c40 x + 12*c41 x + 13*c42 x + 9*c43 x ∧
  162 ≤ 9*c40 x + 12*c41 x + 12*c42 x + 10*c43 x ∧
  12 ≤ 2*c40 x + 2*c41 x + c42 x ∧
  6 ≤ 3*c40 x + 2*c41 x ∧ c41 x < 9 ∧
  admissible (l400 x) (l401 x) ∧
  admissible (l410 x) (l411 x) ∧
  admissible (l420 x) (l421 x) ∧
  admissible (l430 x) (l431 x)

def width (a b : P3) := size3 a + 2*size3 b

def fits (u v w t : Nat) : Bool :=
  decide (3 ≤ u+v) && decide (4 ≤ w+t)

def occupied (u v w t : Nat) : Bool :=
  (v == 0 && t == 0) || fits u v w t

def anyFit (a b : P3) :=
  fits a.1.1.2 b.1.1.2 a.2.2.1 b.2.2.1 ||
  fits a.1.2.1 b.1.2.1 a.2.1.2 b.2.1.2 ||
  fits a.2.1.1 b.2.1.1 a.1.2.2 b.1.2.2

def allFit (a b : P3) :=
  (b.1.1.1 == 0) &&
  occupied a.1.1.2 b.1.1.2 a.2.2.1 b.2.2.1 &&
  occupied a.1.2.1 b.1.2.1 a.2.1.2 b.2.1.2 &&
  occupied a.2.1.1 b.2.1.1 a.1.2.2 b.1.2.2

def quick (a b : P3) : Bool :=
  let u := c30 a + 2*c30 b
  let v := c31 a + 2*c31 b
  let w := c32 a + 2*c32 b
  let n := width a b
  decide (33 ≤ n) && decide (18 ≤ 3*u + 2*v) &&
  decide (162 ≤ 9*u + 10*v + 6*w) &&
  (decide (36 ≤ n) || anyFit a b) &&
  (decide (35 ≤ n) || allFit a b)

def keep (p : P4) : Bool :=
  decide (c41 p < 9) &&
  decide (12 ≤ 2*c40 p + 2*c41 p + c42 p) &&
  decide (162 ≤ 9*c40 p + 12*c41 p + 13*c42 p + 9*c43 p) &&
  decide (162 ≤ 9*c40 p + 12*c41 p + 12*c42 p + 10*c43 p) &&
  decide (6 ≤ 3*c40 p + 2*c41 p) &&
  quick (l400 p) (l401 p) && quick (l410 p) (l411 p) && quick (l420 p) (l421 p)

/-- Sort the slices by width. -/
theorem sorted_rows {a b : P3} (h : admissible a b) :
    ∃ x y z, row x ∧ row y ∧ row z ∧ flags3 a b x y z ∧
      size3 x ≤ size3 y ∧ size3 y ≤ size3 z := by
  obtain ⟨x,y,z,hx,hy,hz,hf⟩ := h
  have sy {a b x y z : Nat} (h : bound a b x y z) : bound a b y x z :=
    ⟨by rw [Nat.add_comm y x,h.1],h.2.2.1,h.2.1,h.2.2.2⟩
  have sz {a b x y z : Nat} (h : bound a b x y z) : bound a b x z y :=
    ⟨by rw [Nat.add_right_comm x z y,h.1],h.2.1,h.2.2.2,h.2.2.1⟩
  have sxy {x y z : P3} (h : flags3 a b x y z) : flags3 a b y x z := by
    obtain ⟨a,b,c,d,e,f,g,k⟩ := h
    exact ⟨sy a,sy b,sy c,sy d,sy e,sy f,sy g,sy k⟩
  have syz {x y z : P3} (h : flags3 a b x y z) : flags3 a b x z y := by
    obtain ⟨a,b,c,d,e,f,g,k⟩ := h
    exact ⟨sz a,sz b,sz c,sz d,sz e,sz f,sz g,sz k⟩
  rcases Nat.le_total (size3 x) (size3 y) with hxy|hyx
  · rcases Nat.le_total (size3 y) (size3 z) with hyz|hzy
    · exact ⟨x,y,z,hx,hy,hz,hf,hxy,hyz⟩
    rcases Nat.le_total (size3 x) (size3 z) with hxz|hzx
    · exact ⟨x,z,y,hx,hz,hy,syz hf,hxz,hzy⟩
    · exact ⟨z,x,y,hz,hx,hy,sxy (syz hf),hzx,hxy⟩
  · rcases Nat.le_total (size3 x) (size3 z) with hxz|hzx
    · exact ⟨y,x,z,hy,hx,hz,sxy hf,hyx,hxz⟩
    rcases Nat.le_total (size3 y) (size3 z) with hyz|hzy
    · exact ⟨y,z,x,hy,hz,hx,syz (sxy hf),hyz,hzx⟩
    · exact ⟨z,y,x,hz,hy,hx,sxy (syz (sxy hf)),hzy,hyx⟩

theorem flags_width {a b x y z : P3} (hf : flags3 a b x y z) :
    width a b = size3 x + size3 y + size3 z := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := hf
  simp only [width,size3,c30,c31,c32,c33,Nat.mul_add]
  have hw := ha.1
  have h1 := hb.1
  have h2 := hc.1
  have h3 := hd.1
  have h4 := he.1
  have h5 := hf.1
  have h6 := hg.1
  have h7 := hh.1
  grind

end Ternary.Support
