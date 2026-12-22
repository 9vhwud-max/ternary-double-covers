import Ternary.JadeSliceFace
import Ternary.HaloLiftAxis

/-! Savings also increase the cost that compatible projected intersections
have to pay on all axes, without fixing a prefix. -/
namespace Ternary.JadeSlice
open Lower Chart DawnMix HaloAxis
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+1))} {r : Fin (d+1) → Fin 3 → Nat}

theorem blockedFee (lo : Floor d) (h : Mixed A M) (i : Fin (d+1))
    (good : Good A M i (r i)) {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    12*2^d*g + 5*2^d*total A (flag i) + 6*2^d*sum3 (r i) ≤
      2*2^d*A.length + 6*census 1 1 (blocked A i) := by
  have u := census_mono 1 1 (fun x => (localPrice h i x).2)
  simp only [census_add,census_mul,census_const,(counts A i).1,(counts A i).2,(counts M i).2,
    show 1+3*1=2*2 by rfl,Nat.mul_pow] at u
  have b := Nat.mul_le_mul_left (2^d) (axisFee lo h i good)
  rw [Nat.pow_succ] at e
  have := congrArg (fun n => n*2^d) e
  grind

private theorem same (n a : Nat) : sumI (fun _ : Fin n => a) = n*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,ih,Nat.succ_mul,Nat.add_comm]

theorem allAxes (lo : Floor d) (h : Mixed A M) (P : HaloLiftAxis.Cuts A)
    (good : ∀ i, Good A M i (r i)) {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    12*(d+1)*g + 6*savings r + 3*(d+1)*A.length ≤
      5*total A pairs + 2*HaloLiftAxis.cost P := by
  have t := sumI_mono (fun i => blockedFee (r:=r) lo h i (good i) e)
  simp only [sumI_add,same,sumI_mul,allFlags] at t
  have a : total A (fun b => d+1-pairs b) + total A pairs = (d+1)*A.length := by
    rw [←total_plus,←total_const]
    apply congrArg (total A);funext b
    exact Nat.sub_add_cancel (pairs_le b)
  have := congrArg (fun n => 2^d*n) a
  have := HaloLiftAxis.best h P
  unfold debt at *
  unfold savings
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem cutTest (lo : Floor d) (h : Mixed A M) (P : HaloLiftAxis.Cuts A)
    (good : ∀ i, Good A M i (r i))
    (u : 5*total A pairs + 2*HaloLiftAxis.cost P <
      12*(d+1) + 6*savings r + 3*(d+1)*A.length) :
    2^(d+1) ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro bad
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt bad)
  have := allAxes lo h P good e.symm
  have := Nat.mul_le_mul_left (12*(d+1)) (show 1 ≤ g by omega)
  omega

theorem pressure (lo : Floor d) (h : Mixed A M) (P : HaloLiftAxis.Cuts A)
    (good : ∀ i, Good A M i (r i)) {g : Nat} (e : A.length+M.length+g=2^(d+1))
    (w : 5*total A pairs ≤ 3*(d+1)*A.length) :
    6*(d+1)*g+3*savings r ≤ HaloLiftAxis.cost P := by
  have := allAxes lo h P good e
  grind

end Ternary.JadeSlice
