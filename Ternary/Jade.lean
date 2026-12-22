import Ternary.JadeTilt
import Ternary.JadeDist
import Ternary.JadeTight

/-! A dichotomy even for a unit loss. One may discard the entire
ordinary list, a narrow mask list and more masks than the loss. -/
namespace Ternary.Jade
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip JadeSlice JadeDist
set_option maxHeartbeats 3200000
variable {d g : Nat} {A M W R N : List (Box (d+3))}

theorem Peel.bounds (t : Peel M W R N) :
    W.length ≤ M.length ∧ overlapMass W [] ≤ overlapMass A M := by
  have p := t.perm.length_eq
  simp only [List.length_append] at p
  refine ⟨by omega,?_⟩
  rw [←doubleCount,←doubleCount]
  apply census_mono;intro x
  have l : qty W [] x ≤ qty A M x := by
    have f := IrisTrim.permTotal t.perm (fun b => tailVol x b%2)
    simp [qty,data,marked,total] at f ⊢
    omega
  exact Nat.mul_le_mul l l

theorem Peel.farBound (t : Peel M W R N) (h : Tight A M) :
    overlapMass W [] ≤ 2^(d+3)*W.length + far W := by
  have b := (Iris.prefixMass W []).1
  rw [List.append_nil] at b
  have n := (List.nodup_append.mp (unique h.1)).2.1
  have u := t.perm.nodup_iff.mp n
  have f := (List.nodup_append.mp (List.nodup_append.mp u).1).1
  have a (c) (m : c ∈ W) : total W (Beacon.jointSize c) ≤ 2^(d+3)+total W (atFar c) := by
    have z := maskRow h (t.perm.mem_iff.mpr
      (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl m)))))
    have v := IrisTrim.permTotal t.perm (atOne c)
    have j : total W (atOne c) = 0 := by
      simp [total] at v z ⊢
      omega
    rw [JadeDist.row,j]
    have := diagonal f c;omega
  have y := total_le W _ _ a
  rw [total_plus,total_const,←fullMass] at y
  exact Nat.le_trans b y

theorem transfer (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (dp : 0 < d) (t : Peel M W R N)
    {r : Fin d → Fin 3 → Nat} (v : Valid A M r) (u z k : Nat) (p : 0 < k)
    (b : d*(z+R.length)+2*u*A.length ≤ 3*d*g+2*savings r+d*A.length)
    (a : W.length ≤ (4*k+1)*z) :
    9*(A.length+M.length)^2+9*g*2^d+2*2^u*A.length ≤ 9*(overlapMass A M+g*g) ∨
    (z ≤ W.length ∧ (256*k+1)^(d/(4*k+1))*W.length^2 ≤
      2*(256*k)^(d/(4*k+1))*overlapMass W []) := by
  rcases Nat.lt_or_ge (weight A) (2^u*A.length) with l|l
  · have c := under u l
    have m := shift lo h e t v (z:=z) (by rw [Nat.mul_assoc 2 u] at b;omega)
    exact Or.inr (concentration dp m k p a)
  have := pointGap h e
  left;rw [Nat.mul_assoc 2 (2^u)];omega

def reserve (s g : Nat) := g+(s+3)/4

theorem residual (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (dp : 0 < d) (gp : 0 < g)
    (t : Peel M W R N) (del : R.length ≤ g + A.length/4)
    (k : Nat) (p : 0 < k) (dense : 8*2^d ≤ k*(A.length+4*g)) :
    9*(A.length+M.length)^2+9*g*2^d+2*2^(d/4)*A.length ≤ 9*(overlapMass A M+g*g) ∨
    (reserve A.length g ≤ W.length ∧ (256*k+1)^(d/(4*k+1))*W.length^2 ≤
      2*(256*k)^(d/(4*k+1))*overlapMass W []) := by
  apply transfer lo h e dp t (automatic h) _ _ _ p
  · have := Nat.mul_le_mul_left d
      (show 2*(reserve A.length g + R.length) ≤ 6*g + A.length by unfold reserve;omega)
    have := Nat.mul_le_mul_right A.length (show 4*(d/4) ≤ d by omega)
    grind
  have := Nat.mul_le_mul_left k
    (show A.length+4*g ≤ 4*reserve A.length g by unfold reserve;omega)
  have := (t.bounds (A:=A)).1
  grind

theorem oneAway (lo : Floor (d+2)) (h : Tight A M)
    (e : A.length+M.length+1=8*2^d) (dp : 0 < d)
    (t : Peel M W R N) (del : R.length ≤ 1 + A.length/4)
    (k : Nat) (p : 0 < k) (dense : 8*2^d ≤ k*(A.length+4))
    (near : 9*(overlapMass A M+1) <
      9*(A.length+M.length)^2+9*2^d+2*2^(d/4)*A.length) :
    reserve A.length 1 ≤ W.length ∧
    (256*k+1)^(d/(4*k+1))*W.length^2 ≤
      2*(256*k)^(d/(4*k+1))*(2^(d+3)*W.length + far W) := by
  rcases residual lo h.1.1 e dp (by decide) t del k p dense with f|⟨a,b⟩
  · omega
  exact ⟨a,Nat.le_trans b (Nat.mul_le_mul_left _ (t.farBound h))⟩

theorem excludeUnit (lo : Floor (d+2)) (h : Mixed A M) (dp : 0 < d)
    (k : Nat) (p : 0 < k) (dense : 8*2^d ≤ k*(A.length+4))
    (near : 9*(overlapMass A M+1) <
      9*(A.length+M.length)^2+9*2^d+2*2^(d/4)*A.length)
    (cap : 2*(256*k)^(d/(4*k+1))*overlapMass A M <
      (256*k+1)^(d/(4*k+1))*(reserve A.length 1)^2) :
    A.length+M.length+1 ≠ 8*2^d := by
  intro e
  have t : Peel M M [] [] := ⟨by simp,by simp⟩
  rcases residual lo h e dp (by decide) t (Nat.zero_le _) k p dense with f|⟨a,b⟩
  · omega
  have v := Nat.pow_le_pow_left a 2
  have u := Nat.mul_le_mul_left (2*(256*k)^(d/(4*k+1))) (t.bounds (A:=A)).2
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ v) (Nat.le_trans b u)) cap

end Ternary.Jade
