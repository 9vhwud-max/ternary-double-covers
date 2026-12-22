import Ternary.EmberAxisBase

/-! Point clipping costs at most one new box per two-element side,
and the clipped occurrence disappears. -/
namespace Ternary.EmberAxis
open Lower Cycle
open scoped Classical
set_option maxHeartbeats 1300000

variable {d : Nat}

noncomputable def dot (x y : Point d) : Nat := if y = x then 1 else 0

theorem hit01 (b : Box d) (x : Point d) : hit b x = 0 ∨ hit b x = 1 := by
  induction d with
  | zero => exact Or.inr rfl
  | succ d ih =>
    have a := ih b.2 x.2
    have b' : b.1.hit x.1 = 0 ∨ b.1.hit x.1 = 1 := by cases b.1 <;> simp [Side.hit] <;> grind
    rw [hit];grind

theorem dotStep (x y : Point (d+1)) :
    dot x y = (Side.one x.1).hit y.1 * dot x.2 y.2 := by
  obtain ⟨i,x⟩ := x;obtain ⟨j,y⟩ := y
  simp [dot,Side.hit];grind

private theorem other : ∀ i j : Fin 3, (Side.omitOne i).hit j = 1 →
    ∃ k : Fin 3, ∀ z, (Side.omitOne i).hit z =
      (Side.one j).hit z + (Side.one k).hit z := by decide

theorem clip (b : Box d) (x : Point d) (m : hit b x = 1) :
    ∃ C : List (Box d), C.length = pairs b ∧
      ∀ y, tally C y + dot x y = hit b y := by
  induction d with
  | zero =>
    refine ⟨[],rfl,fun y => ?_⟩
    cases x;cases y;simp [tally,dot,hit];rfl
  | succ d ih =>
    rw [hit] at m
    have a := hit01 b.2 x.2
    obtain ⟨C,g,w⟩ := ih b.2 x.2 (by rcases a with e|e <;> simp_all)
    have e : b.1.hit x.1 = 1 := by rcases a with z|z <;> simp_all
    cases f : b.1 with
    | one i =>
      have z : x.1 = i := by simp [f,Side.hit] at e;exact e
      refine ⟨front (.one i) C,by simp [pairs,f,g],fun y => ?_⟩
      rw [count_front,dotStep,hit,z,f,←Nat.mul_add,w]
    | omitOne i =>
      rw [f] at e
      obtain ⟨k,t⟩ := other i x.1 e
      refine ⟨((Side.one k,b.2) : Box (d+1)) :: front (.one x.1) C,
        by change (front (.one x.1) C).length+1 = pairs b;rw [len_front,g,pairs,f],fun y => ?_⟩
      change (Side.one k).hit y.1 * hit b.2 y.2 + tally _ _ + _ = _
      rw [count_front,dotStep,hit,f,t,Nat.add_assoc,←Nat.mul_add,w]
      grind

theorem erase (A : List (Box d)) (x : Point d) (m : 0 < tally A x) :
    ∃ B : List (Box d), B.length+1 ≤ A.length+d ∧ ∀ y, tally B y + dot x y = tally A y := by
  induction A with
  | nil => simp [tally] at m
  | cons b A ih =>
    have e (y) : tally (b::A) y = hit b y + tally A y := rfl
    rcases hit01 b x with g|g
    · rw [e,g] at m
      obtain ⟨B,v,w⟩ := ih (by omega)
      refine ⟨b::B,by simp;omega,fun y => ?_⟩
      change hit b y + tally B y + _ = _
      rw [Nat.add_assoc,w,e]
    · obtain ⟨C,k,u⟩ := clip b x g
      refine ⟨C++A,?_,fun y => ?_⟩
      · rw [List.length_append,List.length_cons,k];have := pairs_le b;omega
      rw [count_join,e,←u];omega

/-- Clip two units at a chosen point, first using a mask if one exists. -/
theorem eraseTwo (A : Bag d) (x : Point d) (m : 2 ≤ mass A x) :
    ∃ B : Bag d, price B ≤ price A + 2*(d-1) ∧
      ∀ y, mass B y + 2*dot x y = mass A y := by
  by_cases h : 0 < tally A.m x
  · obtain ⟨B,k,w⟩ := erase A.m x h
    refine ⟨⟨A.s,B⟩,by simp only [price];omega,fun y => ?_⟩
    have := w y;simp only [mass];omega
  · unfold mass at m
    obtain ⟨B,k,w⟩ := erase A.s x (by omega)
    have p := w x
    rw [show dot x x = 1 by simp [dot]] at p
    obtain ⟨C,l,t⟩ := erase B x (by omega)
    refine ⟨⟨C,A.m⟩,by simp only [price];omega,fun y => ?_⟩
    have := w y;have := t y;simp only [mass];omega

theorem trim (A : Bag d) (X : List (Point d)) (f : Point d → Nat)
    (h : ∀ y, mass A y = f y + 2*total X (fun x => dot x y)) :
    ∃ B : Bag d, price B ≤ price A + X.length*(2*(d-1)) ∧ ∀ y, mass B y = f y := by
  induction X generalizing A with
  | nil => exact ⟨A,by simp,fun y => by simpa [total] using h y⟩
  | cons x X ih =>
    have a := h x
    rw [total_cons,show dot x x = 1 by simp [dot]] at a
    obtain ⟨C,k,w⟩ := eraseTwo A x (by omega)
    obtain ⟨B,g,t⟩ := ih C (fun y => by
      have e := h y
      rw [total_cons,←w] at e
      omega)
    refine ⟨B,?_,t⟩
    rw [List.length_cons,Nat.succ_mul];omega

end Ternary.EmberAxis
