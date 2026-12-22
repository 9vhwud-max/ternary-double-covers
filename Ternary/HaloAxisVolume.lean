import Ternary.HaloAxis
import Ternary.HaloVolWidth

/-! A volume condition reducing the axis balance to the blocked windows. -/
namespace Ternary.HaloAxis
open Lower Chart DawnMix EmberPattern BeaconCut HaloWidth
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem full (n : Nat) : mass (top n) (fun _ => 2) = 2*3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [top,mass,ih,Nat.pow_succ];omega

private theorem ordinary (D : Nat) (L : List (Box D)) (k : Nat) :
    2^k * (L.length + total L pairs) ≤ 2^k*k*L.length + total L (vol (top D)) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have t := tangent k (pairs b)
    simp only [total_cons,List.length_cons,top_vol]
    grind

private theorem residual (q r n : Nat) (hr : r < 5)
    (h : 2*243^q*2^(5*q+r) ≤ 256^q*n) :
    10*3^(5*q+r) ≤ (3*r+5-5*(3*r/5))*2^(3*q+3*r/5)*n := by
  have a : 5*3^r ≤ (3*r+5-5*(3*r/5))*2^r*2^(3*r/5) := by
    have u : ∀ i : Fin 5, 5*3^i.val ≤
        (3*i.val+5-5*(3*i.val/5))*2^i.val*2^(3*i.val/5) := by decide
    exact u ⟨r,hr⟩
  rw [Nat.pow_add,Nat.pow_mul,show (256:Nat)^q=(2^5)^q*(2^3)^q by rw [←Nat.mul_pow]] at h
  have u : 2*243^q*2^r ≤ (2^3)^q*n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<(2:Nat)^5 by decide) (n:=q))
    grind
  rw [Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul,show (3:Nat)^5 = 243 by rfl]
  have := Nat.mul_le_mul_left (2*243^q) a
  have := Nat.mul_le_mul_left ((3*r+5-5*(3*r/5))*2^(3*r/5)) u
  grind

theorem width (h : Mixed A M)
    (many : 2*243^((d+1)/5)*2^(d+1) ≤ 256^((d+1)/5)*A.length) :
    5*total A pairs ≤ 3*(d+1)*A.length := by
  let q := (d+1)/5
  let r := (d+1)%5
  have e : 5*q+r=d+1 := by unfold q r;omega
  have t := residual q r A.length (by unfold r;omega) (by rw [e];exact many)
  rw [e] at t
  have v : total A (vol (top (d+1))) + 2*total M (vol (top (d+1))) = 2*3^(d+1) := by
    rw [←mass_tally,←mass_tally,←mass_mul,←mass_add,funext h,full]
  have := ordinary (d+1) A (3*q+3*r/5)
  have b := congrArg (fun m => m*2^(3*q+3*r/5)*A.length)
    (show (3*r+5-5*(3*r/5))+5*(3*q+3*r/5)=3*(d+1)+5 by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (3*q+3*r/5))
  grind

theorem pressure (lo : Floor d) (h : Mixed A M)
    {g : Nat} (e : A.length+M.length+g=2^(d+1))
    (w : 5*total A pairs ≤ 3*(d+1)*A.length) :
    2*(d+1)*2^d*g ≤ debt A := by
  have a : total A (fun b => d+1-pairs b) + total A pairs = (d+1)*A.length := by
    rw [←total_plus,←total_const]
    apply congrArg (total A);funext b
    exact Nat.sub_add_cancel (pairs_le b)
  have b := global lo h e
  have := congrArg (fun n => 2^d*n) a
  have := Nat.mul_le_mul_left (2^d) w
  grind

theorem sparse (lo : Floor d) (h : Mixed A M)
    (many : 2*243^((d+1)/5)*2^(d+1) ≤ 256^((d+1)/5)*A.length)
    (few : debt A < 2*(d+1)*2^d) :
    2^(d+1) ≤ A.length+M.length := by
  apply Nat.le_of_not_gt;intro u
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt u)
  have := pressure lo h e.symm (width h many)
  have := Nat.mul_le_mul_left (2*(d+1)*2^d) (show 1 ≤ g by omega)
  omega

/-- Uniform blocked-window density bound, without the width condition. -/
theorem density (lo : Floor d) (h : Mixed A M)
    {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    6*(d+1)*2^d*256^((d+1)/5)*g ≤ 3*256^((d+1)/5)*debt A +
      243^((d+1)/5)*(d+1)*4^(d+1) := by
  by_cases many : 2*243^((d+1)/5)*2^(d+1) ≤ 256^((d+1)/5)*A.length
  · have := Nat.mul_le_mul_left (3*256^((d+1)/5)) (pressure lo h e (width h many))
    grind
  have a := Nat.mul_le_mul_left (256^((d+1)/5)) (global lo h e)
  have b := Nat.mul_le_mul_left (2*(d+1)*2^d) (Nat.le_of_not_ge many)
  rw [Nat.pow_succ 2 d] at b
  rw [Nat.pow_succ 4 d,show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  grind

end Ternary.HaloAxis
