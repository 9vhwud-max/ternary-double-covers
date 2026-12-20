import Ternary.Active

/-! Carries on independent blocks of one, two or three coordinates. -/
namespace Ternary.Active
open Lower Chart

variable {d : Nat}

def fixed (g : Window d → Nat) (i : Fin d) : Prop :=
  ∀ c u, g (put c i u) = g c

/-- A factorization of a parity function into local tables on independent blocks.
Only the remaining parity needs to ignore the current axes. -/
inductive Blocks : (Window d → Nat) → Prop where
  | zero : Blocks (fun _ => 0)
  | one {g} (tail : Blocks g) (i : Fin d) (fi : fixed g i)
      (T : Cut → Nat) (le : ∀ x, T x ≤ 1) (z : ∀ x, T (some x) = 0) :
      Blocks (fun c => (T (axis c i) + g c) % 2)
  | two {g} (tail : Blocks g) (i j : Fin d) (hij : i ≠ j) (fi : fixed g i) (fj : fixed g j)
      (T : Cut → Cut → Nat) (le : ∀ x y, T x y ≤ 1)
      (z : ∀ x y, T (some x) (some y) = 0) (p : Plane T) :
      Blocks (fun c => (T (axis c i) (axis c j) + g c) % 2)
  | three {g} (tail : Blocks g) (i j k : Fin d)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (fi : fixed g i) (fj : fixed g j) (fk : fixed g k)
      (T : Cut → Cut → Cut → Nat) (le : ∀ x y z, T x y z ≤ 1)
      (zero : ∀ x y z, T (some x) (some y) (some z) = 0)
      (x : ∀ i, Plane (fun j k => T (some i) j k))
      (y : ∀ j, Plane (fun i k => T i (some j) k))
      (z : ∀ k, Plane (fun i j => T i j (some k))) :
      Blocks (fun c => (T (axis c i) (axis c j) (axis c k) + g c) % 2)

private theorem xor1 (T : Cut → Nat) (le : ∀ x, T x ≤ 1) (p : Nat) (hp : p ≤ 1) :
    sum4 (fun x => (T x + p)%2) + (2*sum4 T)*p = sum4 T + 4*p := by
  have := le none; have := le (some 0); have := le (some 1); have := le (some 2)
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> simp only [sum4,sum3,Nat.mul_zero,Nat.mul_one] <;> omega

private theorem xorNext (a b : Cut → Nat) (n p : Nat)
    (e : ∀ x, a x + (2*b x)*p = b x + n*p) :
    sum4 a + (2*sum4 b)*p = sum4 b + (4*n)*p := by
  have := e none; have := e (some 0); have := e (some 1); have := e (some 2)
  simp only [sum4,sum3,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
  omega

private theorem merge {f g : Window d → Nat} {n t : Nat}
    (pos : 0<n) (le : 2*t ≤ n) (hg : 2*census 1 1 g ≤ 4^d)
    (e : n*census 1 1 f + (2*t)*census 1 1 g = t*4^d + n*census 1 1 g) :
    2*census 1 1 f ≤ 4^d := by
  have h := Nat.mul_le_mul_left (n-2*t) hg
  rw [Nat.sub_mul,Nat.sub_mul] at h
  have a := Nat.mul_le_mul_right (2*census 1 1 g) le
  have b := Nat.mul_le_mul_right (4^d) le
  apply Nat.le_of_mul_le_mul_left _ pos
  simp only [Nat.mul_left_comm _ 2] at h a ⊢
  simp only [Nat.mul_assoc] at e b h a
  omega

private theorem finish {f g u : Window d → Nat} (t n : Nat)
    (pos : 0<n) (le : 2*t ≤ n) (hg : 2*census 1 1 g ≤ 4^d)
    (avg : census 1 1 u = n*census 1 1 f)
    (eq : ∀ c, u c + (2*t)*g c = t + n*g c) : 2*census 1 1 f ≤ 4^d := by
  have e := congrArg (census 1 1) (funext eq)
  rw [census_add,census_add,census_mul,census_const,census_mul,avg] at e
  exact merge pos le hg e

theorem blocks_bound {g : Window d → Nat} (h : Blocks g) :
    (∀ c, g c ≤ 1) ∧ 2*census 1 1 g ≤ 4^d := by
  induction h with
  | zero => simp [census_const]
  | @one g tail i fi T le z ih =>
    refine ⟨fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)), ?_⟩
    unfold fixed at fi
    have ht : 2*sum4 T ≤ 4 := by have := le none; simp only [sum4,sum3,z]; omega
    apply finish (sum4 T) 4 (by decide) ht ih.2 (average i _)
    intro c
    simp only [allAt,axis_put_self,fi]
    exact xor1 T le (g c) (ih.1 c)
  | @two g tail i j hij fi fj T le z p ih =>
    refine ⟨fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)), ?_⟩
    unfold fixed at fi fj
    have ht := square_bound T le z p
    let f := fun c => (T (axis c i) (axis c j) + g c) % 2
    have avg : census 1 1 (allAt i (allAt j f)) = 16*census 1 1 f := by
      rw [average,average]; omega
    apply finish (sum4 (fun x => sum4 (T x))) 16 (by decide) (by omega) ih.2 avg
    intro c
    simp only [f,allAt,axis_put_self,axis_put_other _ _ _ _ (Ne.symm hij),fi,fj]
    exact xorNext _ _ 4 _ (fun x => xor1 (T x) (le x) (g c) (ih.1 c))
  | @three g tail i j k hij hik hjk fi fj fk T le z px py pz ih =>
    refine ⟨fun _ => Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)), ?_⟩
    unfold fixed at fi fj fk
    have ht := grid_bound T le z px py pz
    let f := fun c => (T (axis c i) (axis c j) (axis c k) + g c) % 2
    have avg : census 1 1 (allAt i (allAt j (allAt k f))) = 64*census 1 1 f := by
      rw [average,average,average]; omega
    apply finish (sum4 (fun x => sum4 (fun y => sum4 (T x y)))) 64 (by decide)
      (by omega) ih.2 avg
    intro c
    simp only [f,allAt,axis_put_self,axis_put_other _ _ _ _ (Ne.symm hij),
      axis_put_other _ _ _ _ (Ne.symm hik),axis_put_other _ _ _ _ (Ne.symm hjk),fi,fj,fk]
    exact xorNext _ _ 16 _ (fun x => xorNext _ _ 4 _
      (fun y => xor1 (T x y) (le x y) (g c) (ih.1 c)))

theorem independent_blocks {L : List (Box d)} (h : Double L) (hf : Blocks (carry L)) :
    2^d ≤ L.length := by
  have := (blocks_bound hf).2
  have := carry_bound h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  rw [←Nat.mul_pow]
  change 4^d ≤ 2^d * L.length
  omega

end Ternary.Active
