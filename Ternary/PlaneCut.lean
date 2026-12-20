import Ternary.Corner

/-!
# Exact plane cuts, in arbitrary orders of the four symbols

A tight frame consists of two triangle rows and two triangle columns
meeting in four positive cells. No symbol (including the star) is
distinguished and the four remaining cells need not be light.
-/
namespace Ternary.Active.Refine.PlaneCut
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {g : Grid i j}
  {x y z t a b v w : Cut}

/-- The labels in a specified order exhaust the alphabet. -/
def Order (x y z t : Cut) := ∀ f : Cut → Nat, sum4 f = f x + f y + f z + f t

theorem Order.front (o : Order x y z t) : Order y x z t := by
  intro f; rw [o f]; omega
theorem Order.back (o : Order x y z t) : Order x y t z := by
  intro f; rw [o f]; omega

def N (L : List (Box d)) (g : Grid i j) (u r : Cut) := count L (g.cell u r)
def H (g : Grid i j) (u r : Cut) (B : Box d) := oddHit (g.cell u r) B

def Split (m n : Nat) := (m = 0 ∧ n = 2) ∨ (m = 2 ∧ n = 0)

theorem Split.flip {m n : Nat} (h : Split m n) : Split n m := by
  unfold Split at *; omega

structure Frame (L : List (Box d)) (g : Grid i j) (x y z t a b v w : Cut) : Prop where
  hor : Order x y z t
  ver : Order a b v w
  xa : N L g x a = 2
  ya : N L g y a = 2
  xb : N L g x b = 2
  yb : N L g y b = 2
  ha : Split (N L g z a) (N L g t a)
  hb : Split (N L g z b) (N L g t b)
  vx : Split (N L g x v) (N L g x w)
  vy : Split (N L g y v) (N L g y w)

theorem Frame.xy (p : Frame L g x y z t a b v w) : Frame L g y x z t a b v w :=
  ⟨p.hor.front,p.ver,p.ya,p.xa,p.yb,p.xb,p.ha,p.hb,p.vy,p.vx⟩

theorem Frame.ab (p : Frame L g x y z t a b v w) : Frame L g x y z t b a v w :=
  ⟨p.hor,p.ver.front,p.xb,p.yb,p.xa,p.ya,p.hb,p.ha,p.vx,p.vy⟩

theorem Frame.zt (p : Frame L g x y z t a b v w) : Frame L g x y t z a b v w :=
  ⟨p.hor.back,p.ver,p.xa,p.ya,p.xb,p.yb,p.ha.flip,p.hb.flip,p.vx,p.vy⟩

theorem Frame.vw (p : Frame L g x y z t a b v w) : Frame L g x y z t a b w v :=
  ⟨p.hor,p.ver.back,p.xa,p.ya,p.xb,p.yb,p.ha,p.hb,p.vx.flip,p.vy.flip⟩

def transpose (g : Grid i j) : Grid j i where
  cell u q := g.cell q u
  apart := Ne.symm g.apart
  row u q s := g.col q u s
  col u q s := g.row q u s

theorem Frame.swap (p : Frame L g x y z t a b v w) : Frame L (transpose g) a b v w x y z t :=
  ⟨p.ver,p.hor,p.xa,p.xb,p.ya,p.yb,p.vx,p.vy,p.ha,p.hb⟩

private theorem uniform {B : Box d} {c : Window d}
    (e : oddHit (put c i x) B = 1) : overlap x (axis B i) = 1 := by
  obtain ⟨n,hn⟩ := factor c B i
  unfold oddHit at e
  rw [hn] at e
  rcases overlap_cases x (axis B i) with k|k|k <;> rw [k] at e <;> omega

/-- A box incident with two columns has the same pattern on both. -/
theorem agree {B : Box d} (p : H g x a B = 1) (q : H g y b B = 1) (v : Cut) :
    H g x v B = H g y v B := by
  have hi := uniform (i:=i) (c:=g.cell x a) (x:=x) (B:=B) (by rw [g.row]; exact p)
  have hj := uniform (i:=i) (c:=g.cell y b) (x:=y) (B:=B) (by rw [g.row]; exact q)
  obtain ⟨n,hn⟩ := factor (g.cell x v) B i
  simp only [g.row] at hn
  unfold H oddHit; rw [hn,hn,hi,hj]

theorem bit (g : Grid i j) (x a : Cut) (B : Box d) : H g x a B ≤ 1 :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0<2))

theorem zero {B : Box d} (m : B ∈ L) (e : N L g x a = 0) : H g x a B = 0 := absent m e

theorem span (g : Grid i j) (o : Order x y z t) (a : Cut) (B : Box d) :
    H g x a B + H g y a B + H g z a B + H g t a B = 0 ∨
    H g x a B + H g y a B + H g z a B + H g t a B = 2 := by
  have e := odd_parity (g.cell x a) B i
  have up : allAt i (fun p => oddHit p B) (g.cell x a) ≤ 2 := by
    obtain ⟨n,hn⟩ := factor (g.cell x a) B i
    simp only [allAt,sum4,sum3,oddHit,hn]
    cases axis B i with
    | one p | omitOne p =>
      rcases (by omega : p=0 ∨ p=1 ∨ p=2) with rfl|rfl|rfl <;>
        simp [overlap,Side.hit] <;> omega
  unfold Order at o
  simp only [allAt,g.row,o] at e up
  unfold H
  omega

theorem upright (g : Grid i j) (o : Order a b v w) (x : Cut) (B : Box d) :
    H g x a B + H g x b B + H g x v B + H g x w B = 0 ∨
    H g x a B + H g x b B + H g x v B + H g x w B = 2 :=
  span (transpose g) o x B

theorem total_eq {f q : Box d → Nat} (e : ∀ B ∈ L, f B = q B) : total L f = total L q :=
  Nat.le_antisymm (total_le L f q fun B m => Nat.le_of_eq (e B m))
    (total_le L q f fun B m => Nat.le_of_eq (e B m).symm)

def pair (g : Grid i j) (x a y b : Cut) (B : Box d) :=
  if H g x a B = 1 ∧ H g y b B = 1 then 1 else 0

/-- Count the rectangles containing both opposite corners. -/
def F (L : List (Box d)) (g : Grid i j) (x a y b : Cut) := total L (pair g x a y b)

theorem F.reverse (L : List (Box d)) (g : Grid i j) (x a y b : Cut) :
    F L g x a y b = F L g y b x a := by
  apply total_eq; intro B _; simp only [pair,and_comm]

theorem F.cross (L : List (Box d)) (g : Grid i j) (x a y b : Cut) :
    F L g x a y b = F L g x b y a := by
  apply total_eq; intro B _
  have e : (H g x a B = 1 ∧ H g y b B = 1) ↔ (H g x b B = 1 ∧ H g y a B = 1) := by
    constructor <;> rintro ⟨u,r⟩ <;> exact ⟨(agree u r _).trans r,(agree u r _).symm.trans u⟩
  simp [pair,e]

theorem F.swap (L : List (Box d)) (g : Grid i j) (x a y b : Cut) :
    F L g y a x b = F L g x a y b :=
  (F.reverse L g y a x b).trans (F.cross L g x b y a)

theorem F.mirror (L : List (Box d)) (g : Grid i j) (x a y b : Cut) :
    F L (transpose g) a x b y = F L g x a y b := rfl

/-- Every pair of positive cells in a triangle shares exactly one box. -/
theorem bridge (p : Frame L g x y z t a b v w) : F L g x a y a = 1 := by
  have row (B : Box d) (m : B ∈ L) : H g x a B + H g y a B =
      H g z a B + H g t a B + 2 * pair g x a y a B := by
    have k := span g p.hor a B
    have := bit g x a B; have := bit g y a B
    have := bit g z a B; have := bit g t a B
    have ze : H g z a B = 0 ∨ H g t a B = 0 :=
      p.ha.elim (fun h => .inl (zero m h.1)) (fun h => .inr (zero m h.2))
    unfold pair
    split <;> omega
  have e := total_eq row
  rw [total_plus,total_plus,total_plus,total_scale] at e
  change N L g x a + N L g y a = N L g z a + N L g t a + 2 * F L g x a y a at e
  have h := p.ha; unfold Split at h
  rw [p.xa,p.ya] at e
  omega

theorem at_most_one (p : Frame L g x y z t a b v w) : F L g x a y b ≤ 1 := by
  rw [←bridge p]
  apply total_le
  intro B _
  by_cases e : H g x a B = 1 ∧ H g y b B = 1
  · have r := (agree e.1 e.2 a).symm.trans e.1
    simp [pair,e,r]
  simp [pair,e]

/-- If parallel rows use opposite missing symbols, any box joining
the two crossings in the first column must also use the second column. -/
theorem forced (p : Frame L g x y z t a b v w) (ne : N L g z a ≠ N L g z b) :
    F L g x a y b = 1 := by
  apply Nat.le_antisymm (at_most_one p)
  have col : F L g x a x b = 1 := bridge p.swap
  rw [←col]
  apply total_le
  intro B m
  by_cases hit : H g x a B = 1 ∧ H g x b B = 1
  · have e (u) (he : H g u a B = 1) : H g u b B = 1 := (agree he hit.1 b).trans hit.2
    have k := span g p.hor a B
    have s := p.ha; have r := p.hb
    unfold Split at s r
    have za : H g z a B = 0 := by
      by_cases hz : N L g z a = 0
      · exact zero m hz
      have := zero m (show N L g z b = 0 by omega)
      have := bit g z a B; have := e z
      omega
    have ta : H g t a B = 0 := by
      by_cases ht : N L g t a = 0
      · exact zero m ht
      have := zero m (show N L g t b = 0 by omega)
      have := bit g t a B; have := e t
      omega
    have ya : H g y a B = 1 := by omega
    have yb := e y ya
    simp [pair,hit.1,hit.2,yb]
  simp [pair,hit]

end Ternary.Active.Refine.PlaneCut
