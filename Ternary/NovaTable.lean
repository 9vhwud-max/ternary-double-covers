import Ternary.MintDual

/-! Integer certificate for a changing axis with singleton sides. -/
namespace Ternary.Nova
open MintDual
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

private def test (n x y z : Nat) : Bool :=
  if n < x+y+z ∧ x+y+z+2 ≤ 2*n then
    let f := 2*n-(x+y+z)
    let k := min ((n-f)/3) (x/2)
    let Q := basic f + (basic x+basic y+basic z) + 16*k
    decide (Q ≤ 2*basic n ∧ (13 ≤ n → 3 ≤ f → Q < 32*(n+1)))
  else true

private theorem cert : ∀ n : Fin 15, ∀ z : Fin n.val,
    ∀ y : Fin (z.val+1), ∀ x : Fin (y.val+1),
    test n.val x.val y.val z.val = true := by decide +kernel

private theorem sorted (n x y z f b : Nat) (small : n ≤ 14)
    (j : x ≤ y) (k : y ≤ z) (l : z < n) (a : 2 ≤ f ∧ f < n)
    (d : x+y+z+f=2*n) (u : 3*b+f ≤ n) (v : 2*b ≤ x) :
    basic f + (basic x+basic y+basic z) + 16*b ≤ 2*basic n ∧
    (13 ≤ n → 3 ≤ f → basic f + (basic x+basic y+basic z) + 16*b < 32*(n+1)) := by
  have t : test n x y z = true := cert ⟨n,by omega⟩ ⟨z,l⟩
    ⟨y,Nat.lt_succ_of_le k⟩ ⟨x,Nat.lt_succ_of_le j⟩
  unfold test at t
  rw [ite_eq_left (by omega),show 2*n-(x+y+z)=f by omega] at t
  simp only [decide_eq_true_eq] at t
  exact ⟨by omega,fun i w => by have := t.2 i w;omega⟩

theorem table (n x y z f b : Nat) (small : n ≤ 14)
    (hx : 2*b ≤ x ∧ x < n) (hy : 2*b ≤ y ∧ y < n) (hz : 2*b ≤ z ∧ z < n)
    (d : x+y+z+f=2*n) (a : 2 ≤ f ∧ f < n) (u : 3*b+f ≤ n) :
    basic f + (basic x+basic y+basic z) + 16*b ≤ 2*basic n ∧
    (13 ≤ n → 3 ≤ f → basic f + (basic x+basic y+basic z) + 16*b < 32*(n+1)) := by
  have r (i j k : Nat) (q : i ≤ j ∧ j ≤ k ∧ k < n ∧ i+j+k+f=2*n ∧ 2*b ≤ i) :=
    sorted n i j k f b small q.1 q.2.1 q.2.2.1 a q.2.2.2.1 u q.2.2.2.2
  rcases (show (x≤y ∧ y≤z) ∨ (x≤z ∧ z≤y) ∨ (y≤x ∧ x≤z) ∨
    (y≤z ∧ z≤x) ∨ (z≤x ∧ x≤y) ∨ (z≤y ∧ y≤x) by omega) with w|w|w|w|w|w
  · exact r x y z (by omega)
  · have := r x z y (by omega);omega
  · have := r y x z (by omega);omega
  · have := r y z x (by omega);omega
  · have := r z x y (by omega);omega
  · have := r z y x (by omega);omega

end Ternary.Nova
