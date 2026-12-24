import Init

/-! Integer recurrence certificate. Values are in eighths of the
per-box mark count, not in units of the tail mark count. -/
namespace Ternary.MintTable
set_option maxHeartbeats 6000000

def rate : Nat → Nat
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 16
  | 4 => 24
  | 5 => 32
  | 6 => 42
  | 7 => 52
  | 8 => 62
  | 9 => 75
  | 10 => 85
  | 11 => 95
  | _ => 109

theorem base (n : Nat) (small : n ≤ 12) : 4*n ≤ rate n := by
  exact (show ∀ a : Fin 13, 4*a.val ≤ rate a.val by decide) ⟨n,by omega⟩

private def test (n x y z : Nat) : Bool :=
  if 2 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z < n ∧ n+3 ≤ x+y+z ∧ x+y+z ≤ 2*n ∧
      x+y+z+1 ≠ 2*n ∧ ¬ (n=6 ∧ x=4 ∧ y=4 ∧ z=4) then
    let f := 2*n-(x+y+z)
    let k := min (n/3) (n+f-z)
    rate f + 8*k + (rate x+rate y+rate z) ≤ 2*rate n
  else true

private theorem certificate : ∀ n : Fin 13, ∀ z : Fin n.val,
    ∀ y : Fin (z.val+1), ∀ x : Fin (y.val+1),
    test n.val x.val y.val z.val = true := by decide +kernel

private theorem sorted (n x y z f b : Nat) (small : n ≤ 12)
    (nf : f ≠ 1) (special : ¬ (n=6 ∧ x=4 ∧ y=4 ∧ z=4))
    (a : 2 ≤ x) (j : x ≤ y) (k : y ≤ z) (l : z < n)
    (d : x+y+z+f=2*n) (e : f+3 ≤ n) (u : 3*b ≤ n) (v : b+z ≤ n+f) :
    rate f+8*b+(rate x+rate y+rate z) ≤ 2*rate n := by
  have t : test n x y z = true := certificate ⟨n,by omega⟩ ⟨z,l⟩
    ⟨y,Nat.lt_succ_of_le k⟩ ⟨x,Nat.lt_succ_of_le j⟩
  unfold test at t
  rw [ite_eq_left (by omega),show 2*n-(x+y+z)=f by omega] at t
  simp only [decide_eq_true_eq] at t
  omega

theorem step (n x y z f b : Nat) (small : n ≤ 12)
    (nf : f ≠ 1) (special : ¬ (n=6 ∧ x=4 ∧ y=4 ∧ z=4))
    (hx : 2 ≤ x ∧ x < n ∧ b+x ≤ n+f) (hy : 2 ≤ y ∧ y < n ∧ b+y ≤ n+f)
    (hz : 2 ≤ z ∧ z < n ∧ b+z ≤ n+f)
    (d : x+y+z+f=2*n) (e : f+3 ≤ n) (u : 3*b ≤ n) :
    rate f+8*b+(rate x+rate y+rate z) ≤ 2*rate n := by
  have r (i j k : Nat) (q : 2 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k < n ∧ i+j+k+f=2*n ∧ b+k ≤ n+f ∧
      ¬ (n=6 ∧ i=4 ∧ j=4 ∧ k=4)) :=
    sorted n i j k f b small nf (by omega) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 e u q.2.2.2.2.2.1
  rcases (show (x≤y ∧ y≤z) ∨ (x≤z ∧ z≤y) ∨ (y≤x ∧ x≤z) ∨
    (y≤z ∧ z≤x) ∨ (z≤x ∧ x≤y) ∨ (z≤y ∧ y≤x) by omega) with w|w|w|w|w|w
  · exact r x y z (by omega)
  · have := r x z y (by omega);omega
  · have := r y x z (by omega);omega
  · have := r y z x (by omega);omega
  · have := r z x y (by omega);omega
  · have := r z y x (by omega);omega

end Ternary.MintTable
