import Ternary.IslandSizeTable

/-! Equality cases of the capacity bounds at a few small sizes. -/
namespace Ternary.Active.Refine.SmallGrid

private def test (n m a b c : Nat) : Bool :=
  let e := n-(a+b+c)
  decide (e ≤ c →
    m ≤ capacity a + capacity b + capacity c + capacity e +
      min (n/3) (min ((b+c+e)/2) (c+e)) →
        (n=44 ∧ ((a=27 ∧ b=9 ∧ c=8 ∧ e=0) ∨ (a=26 ∧ b=9 ∧ c=9 ∧ e=0) ∨
          (a=15 ∧ b=15 ∧ c=14 ∧ e=0))) ∨
        (n=26 ∧ a=9 ∧ b=9 ∧ c=8 ∧ e=0) ∨
        (n=27 ∧ a=9 ∧ b=9 ∧ c=9 ∧ e=0))

private def grid (n m : Nat) : Bool :=
  through (fun a =>
    through (fun b =>
      through (test n m a b) (min b (n-(a+b))))
      (min a (n-a))) (n-1)

set_option maxHeartbeats 1200000 in
private theorem checked {n m : Nat}
    (h : n=44 ∧ m=45 ∨ n=26 ∧ m=24 ∨ n=27 ∧ m=27) :
    grid n m = true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem tight {n m a b c e t A B C E : Nat}
    (h : n=44 ∧ m=45 ∨ n=26 ∧ m=24 ∨ n=27 ∧ m=27)
    (ab : b ≤ a) (bc : c ≤ b) (ce : e ≤ c)
    (tot : a+b+c+e=n)
    (aa : A ≤ capacity a) (bb : B ≤ capacity b) (cc : C ≤ capacity c) (ee : E ≤ capacity e)
    (hi : m ≤ A+B+C+E+t) (pos : 0<t)
    (all : 3*t ≤ n) (three : 2*t ≤ b+c+e) (two : t ≤ c+e) :
    A+B+C+E+t=m ∧
    ((n=44 ∧ ((a=27 ∧ A=27 ∧ t=8) ∨ (a=26 ∧ A=24 ∧ t=9) ∨ t=14)) ∨
      (n=26 ∧ t=8) ∨ (n=27 ∧ t=9)) := by
  have p := extract (checked h) a (by omega)
  have q := extract p b (by omega)
  have r := extract q c (by omega)
  unfold test at r
  rw [show n-(a+b+c) = e by omega] at r
  have k := (of_decide_eq_true r) ce (by omega)
  rcases k with ⟨rfl,⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    (simp only [show capacity 0 = 0 by rfl,show capacity 8 = 4 by rfl,
      show capacity 9 = 6 by rfl,show capacity 14 = 9 by rfl,show capacity 15 = 11 by rfl,
      show capacity 26 = 24 by rfl,show capacity 27 = 27 by rfl] at aa bb cc ee; omega)
end Ternary.Active.Refine.SmallGrid
