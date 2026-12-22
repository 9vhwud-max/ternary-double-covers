import Ternary.LimeEnergyChoose

/-! A product bound from the union of collision neighbourhoods. -/
namespace Ternary.LimeEnergy
open Lower Chart Active SupportCode DawnMix Kite
set_option maxHeartbeats 4600000
variable {d : Nat} {A M : List (Box d)}

private theorem site (a m s C R H : Nat) (u : a ≤ s) (h : C*m ≤ C*R+H) :
    C*((a+m)*(a+m)) ≤ C*(m+(s+2)*a) +
      (C*R+H+2*C*s)*((if 2 ≤ m then 1 else 0)*m) := by
  have := Nat.mul_le_mul_left (C*a) u
  split
  · have := Nat.mul_le_mul_right m h
    have := Nat.mul_le_mul_left (C*m) u
    grind
  · rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> grind

theorem costs (A M : List (Box d)) (r : Nat) :
    choose d r*Iris.energy (A++M) ≤
      choose d r*(2^d*M.length+(A.length+2)*(2^d*A.length)) +
      (choose d r*3^r+risk M+2*choose d r*A.length)*risk M := by
  have v (x : Window d) : count (A++M) x = count A x + count M x := by simp [count,total]
  have z := census_mono 1 1 (fun x => site _ _ _ _ _ _ (card A x) (height M x r))
  rw [census_mul,census_add,census_mul,census_mul,census_add,census_mul,census_count,
    census_count] at z
  have a := book M
  unfold shared at a
  rw [←a] at z
  unfold Iris.energy
  simp only [v];exact z

private theorem scaleH (G H N V C : Nat) (u : 4*H ≤ N*V) (v : G*V*V ≤ 64*C) :
    G*H*H ≤ 4*C*N*N := by
  have a := Nat.mul_le_mul_left G (Nat.mul_le_mul u u)
  have b := Nat.mul_le_mul_right (N*N) v
  grind

private theorem mainH (G H N V C R s : Nat)
    (u : 4*H ≤ N*V) (v : G*V*R ≤ N) (w : s ≤ R) :
    G*((C*R+2*C*s)*H) ≤ C*N*N := by
  have a := Nat.mul_le_mul_left C (Nat.mul_le_mul_right (4*H) w)
  have b := Nat.mul_le_mul_left (C*G*R) u
  have c := Nat.mul_le_mul_left (C*N) v
  have := Nat.mul_le_mul_left G a
  grind

private theorem mainN (G N V s m g : Nat) (e : s+m+g=N)
    (u : s*s ≤ V) (v : G*V ≤ N) (w : g ≤ V) :
    G*(N*m+(s+2)*(N*s)) ≤ G*(s+m)^2 + 3*N*N := by
  have k : s ≤ V := by
    by_cases y : s=0
    · omega
    have := Nat.mul_le_mul_left s (show 1 ≤ s by omega);omega
  have a := Nat.mul_le_mul_left (G*N) (show s*s+s+g ≤ 3*V by omega)
  have b := Nat.mul_le_mul_right N v
  have c := Nat.mul_le_mul_left (G*g) (show s+m ≤ N by omega)
  have := congrArg (fun t => G*t*(s+m)) e
  grind

private theorem finish (G U H N V C R s m g : Nat) (e : s+m+g=N)
    (u : s*s ≤ V) (v : G*V*R ≤ N) (w : s ≤ R) (y : G*V*V ≤ 64*C)
    (n : 2*V ≤ N) (cp : 0<C) (rp : 0<R) (l : g ≤ V) (h : 4*H ≤ N*V)
    (cost : C*U ≤ C*(N*m+(s+2)*(N*s))+(C*R+H+2*C*s)*H) :
    G*U ≤ (G+32)*(s+m)^2 := by
  have k := scaleH G H N V C h y
  have j := mainH G H N V C R s h v w
  have a := mainN G N V s m g e u
    (Nat.le_trans (Nat.le_mul_of_pos_right _ rp) v) l
  have b := Nat.mul_le_mul_left C a
  have t := Nat.mul_le_mul_left G cost
  have z : N ≤ 2*(s+m) := by omega
  have := Nat.mul_le_mul_left C (Nat.mul_le_mul z z)
  apply Nat.le_of_mul_le_mul_left _ cp
  grind

theorem energy (h : Mixed A M) (p : A.length+M.length ≤ 2^d) (G V r : Nat)
    (l : A.length*A.length ≤ V) (n : 2*V ≤ 2^d) (w : A.length ≤ 3^r)
    (v : G*V*3^r ≤ 2^d) (y : G*V*V ≤ 64*choose d r) (cp : 0<choose d r) :
    G*Iris.energy (A++M) ≤ (G+32)*(A.length+M.length)^2 := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le p
  have a := EmberLift.edgeDemand (k:=g) h (by omega)
  have c := (EmberLift.tight A).1
  have f := Kite.sparse (g:=g) h (by omega)
  have t := Nat.mul_le_mul_left (2^d) l
  exact finish G _ _ _ V _ _ _ _ g e.symm l v w y n cp (Nat.pow_pos (by decide))
    (by omega) (by omega) (costs A M r)

end Ternary.LimeEnergy
