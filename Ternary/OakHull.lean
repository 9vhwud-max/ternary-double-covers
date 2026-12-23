import Ternary.NettleLift

/-! The convex prices on the first three ranks in a modular child. -/
namespace Ternary.Oak
open Lower Chart Joint Support Xylem Wren Mallow Nettle
open Active (Modular)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure Local (x : P3) : Prop extends Entry x where
  res : (c30 x + 2*c31 x)%4 = 2
  unit : c30 x = 0 → x.1.1.2 ≠ 1 ∧ x.1.2.1 ≠ 1 ∧ x.2.1.1 ≠ 1

theorem leaf {L : List (Box 3)} (h : Modular L) : Local (raw3 L) :=
  ⟨entry h,low3 h,(rows_raw h).2.2.2⟩

variable {x y z u v : P3}

private theorem failSmall {a b c : Nat}
    (short : (a=2 ∧ b=0 ∧ c<7) ∨ (a=2 ∧ b=2 ∧ c<4) ∨
             (a=2 ∧ b=4 ∧ c<2) ∨ (a=4 ∧ b=1 ∧ c<3)) :
    visit a b c 0 (fun _ => false) = true := by
  have test : upto (fun k => visit 2 0 k 0 (fun _ => false)) 6 = true ∧
      upto (fun k => visit 2 2 k 0 (fun _ => false)) 3 = true ∧
      upto (fun k => visit 2 4 k 0 (fun _ => false)) 1 = true ∧
      upto (fun k => visit 4 1 k 0 (fun _ => false)) 2 = true := by decide +kernel
  rcases short with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · exact upto_use (v:=c) (f:=fun k => visit 2 0 k 0 (fun _ => false)) test.1 (by omega : c ≤ 6)
  · exact upto_use (v:=c) (f:=fun k => visit 2 2 k 0 (fun _ => false)) test.2.1 (by omega : c ≤ 3)
  · exact upto_use (v:=c) (f:=fun k => visit 2 4 k 0 (fun _ => false)) test.2.2.1 (by omega : c ≤ 1)
  · exact upto_use (v:=c) (f:=fun k => visit 4 1 k 0 (fun _ => false)) test.2.2.2 (by omega : c ≤ 2)

theorem Local.low (h : Local x) :
    (c30 x=2 → c31 x=0 → 7 ≤ c32 x) ∧ (c30 x=2 → c31 x=2 → 4 ≤ c32 x) ∧
    (c30 x=2 → c31 x=4 → 2 ≤ c32 x) ∧ (c30 x=4 → c31 x=1 → 3 ≤ c32 x) := by
  let t := shape (c30 x) x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 0
  have test : legal t = true := Bool.and_eq_true_iff.mpr ⟨h.gate,decide_eq_true h.unit⟩
  suffices ¬((c30 x=2 ∧ c31 x=0 ∧ c32 x<7) ∨ (c30 x=2 ∧ c31 x=2 ∧ c32 x<4) ∨
      (c30 x=2 ∧ c31 x=4 ∧ c32 x<2) ∨ (c30 x=4 ∧ c31 x=1 ∧ c32 x<3)) by
    exact ⟨fun a b => Nat.le_of_not_lt fun c => this (.inl ⟨a,b,c⟩),
      fun a b => Nat.le_of_not_lt fun c => this (.inr (.inl ⟨a,b,c⟩)),
      fun a b => Nat.le_of_not_lt fun c => this (.inr (.inr (.inl ⟨a,b,c⟩))),
      fun a b => Nat.le_of_not_lt fun c => this (.inr (.inr (.inr ⟨a,b,c⟩)))⟩
  intro s
  have er := failSmall (a:=c30 x) (b:=c31 x) (c:=c32 x) s
  have w := visit_use (fun _ => false) t test er
  change false = true at w
  contradiction

def credit (n a b c h : Nat) : Prop :=
    42*n ≤ 7*a+6*b+6*c ∧ 126*n ≤ 21*a+26*b+12*c ∧
    (h < 4 → 14*n ≤ a+2*b+2*c ∧ 34*n ≤ 3*a+6*b+4*c) ∧
    (h < 6 → 7*n ≤ a+b+c ∧ 17*n ≤ 2*a+3*b+2*c ∧ 74*n ≤ 9*a+14*b+8*c)

instance (n a b c h : Nat) : Decidable (credit n a b c h) := by
  unfold credit; infer_instance

theorem Local.price (h : Local x) (cap : fits x v = true) :
    credit 1 (c30 x) (c31 x) (c32 x) (c30 v) := by
  have ub : c30 x ≤ c30 v := by
    simp only [Xylem.fits,Bool.and_eq_true,decide_eq_true_eq] at cap
    exact cap.1.1.1.1.1.1.2
  have r := h.res
  have b := h.blank
  have l := h.residual.1
  have t (s : c30 x=0) (e : c31 x=3) := (h.thin s e).2.1
  obtain ⟨f,g,j,k⟩ := h.low
  simp only [credit,P0] at ub r b l t f g j k ⊢
  have d : (c30 x=0 ∧ 7 ≤ c31 x+c32 x ∧ 3 ≤ c31 x) ∨
      (c30 x=2 ∧ 6 ≤ c31 x+c32 x ∧ 14 ≤ 3*c31 x+2*c32 x) ∨
      (c30 x=4 ∧ 1 ≤ c31 x ∧ 9 ≤ 3*c31 x+2*c32 x) ∨
      6 ≤ c30 x := by
    simp only [P0]
    have u : c30 x=0 ∨ c30 x=2 ∨ c30 x=4 ∨ 6 ≤ c30 x := by simp only [P0]; omega
    rcases u with h0|h0|h0|h0 <;> simp only [P0] at h0
    · have := b h0
      by_cases y : c31 x=3
      · have := t h0 y
        simp only [P0] at y; omega
      by_cases y' : c31 x=5
      · have := l h0 y'
        simp only [P0] at y'; omega
      simp only [P0] at y y'; omega
    · have := f h0
      have := g h0
      have := j h0
      omega
    · have := k h0
      omega
    · exact .inr (.inr (.inr h0))
  clear r b l t f g j k
  simp only [P0] at d
  rcases d with h0|h0|h0|h0 <;> omega

theorem triple {a b c d e f g i j h : Nat}
    (p : credit 1 a b c h) (q : credit 1 d e f h) (r : credit 1 g i j h) :
    credit 3 (a+d+g) (b+e+i) (c+f+j) h := by
  rcases p with ⟨p0,p1,p2,p3⟩
  rcases q with ⟨q0,q1,q2,q3⟩
  rcases r with ⟨r0,r1,r2,r3⟩
  unfold credit
  refine ⟨?_,?_,?_,?_⟩
  · clear p1 q1 r1 p2 q2 r2 p3 q3 r3
    omega
  · clear p0 q0 r0 p2 q2 r2 p3 q3 r3
    omega
  · intro t
    obtain ⟨a1,b1⟩ := p2 t
    obtain ⟨a2,b2⟩ := q2 t
    obtain ⟨a3,b3⟩ := r2 t
    clear p0 q0 r0 p1 q1 r1 p2 q2 r2 p3 q3 r3
    constructor
    · clear b1 b2 b3; omega
    · clear a1 a2 a3; omega
  · intro t
    obtain ⟨a1,b1,c1⟩ := p3 t
    obtain ⟨a2,b2,c2⟩ := q3 t
    obtain ⟨a3,b3,c3⟩ := r3 t
    clear p0 q0 r0 p1 q1 r1 p2 q2 r2 p3 q3 r3
    refine ⟨?_,?_,?_⟩
    · clear b1 b2 b3 c1 c2 c3; omega
    · clear a1 a2 a3 c1 c2 c3; omega
    · clear a1 a2 a3 b1 b2 b3; omega

def down (u v : P3) := decide (credit 3 (c30 u) (c31 u) (c32 u) (c30 v))

theorem down_ok (s : Section u v x y z) (p : Local x) (q : Local y) (r : Local z) :
    down u v = true := by
  unfold down
  apply decide_eq_true
  rw [s.total,pt_add,pt_add,first_add,first_add,next_add,next_add]
  exact triple (p.price s.px) (q.price s.py) (r.price s.pz)

end Ternary.Oak
