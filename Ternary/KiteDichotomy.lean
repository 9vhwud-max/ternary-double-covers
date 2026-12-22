import Ternary.KiteHub
import Ternary.EmberLiftSeven
import Ternary.HaloLiftAxis

/-! The seven-box case has no truly mixed axis. -/
namespace Ternary.Kite
open Lower Chart DawnMix CometCore CometInd Beacon HaloAxis KiteCore
open scoped Classical
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem singleLength (A : List (Box (d+1))) (i : Fin (d+1)) :
    (HaloLiftAxis.singles A i).length = total A (flag i) := by
  induction A with
  | nil => rfl
  | cons b A ih => simp [HaloLiftAxis.singles] at ih ⊢;exact ih

theorem polynomial (h : Mixed A M) (lo : KiteCore.Local A M) (i : Fin (d+1))
    {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    12*g + 6*total A (flag i) ≤ 2*A.length + total A (flag i)*total A (flag i) := by
  have a := KiteCore.localSlot lo h i e
  have b := HaloLiftAxis.axisAll h i
  have c := HaloLiftAxis.cheaper (HaloLiftAxis.singles A i)
  have f := (EmberLift.tight (HaloLiftAxis.singles A i)).1
  rw [singleLength] at f
  have := Nat.mul_le_mul_left (2^d) c
  have := Nat.mul_le_mul_left (2^d) f
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem coarse (h : Mixed A M) (lo : KiteCore.Local A M)
    (bad : A.length+M.length < 2^(d+1)) (s : A.length=7) (i : Fin (d+1)) :
    total A (flag i)=0 ∨ 6 ≤ total A (flag i) := by
  obtain ⟨g,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt bad)
  have := polynomial h lo i e.symm
  let n := total A (flag i)
  change 12*g+6*n ≤ 2*A.length+n*n at this
  by_cases z : n=0 ∨ 6 ≤ n
  · exact z
  rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 by omega) with l|l|l|l|l <;>
    rw [l] at this <;> omega

def tag (i : Fin (d+1)) (v : Fin 3) (b : Box (d+1)) :=
  if axis b i = .one v then 1 else 0

private theorem tagLe (i : Fin (d+1)) (v : Fin 3) (b : Box (d+1)) :
    tag i v b ≤ flag i b := by
  unfold tag flag
  split
  · next e =>
    rw [e];exact (by have f (a : Fin 3) : 1 ≤ 2-size (.one a) := by revert a;decide
                     exact f v)
  · exact Nat.zero_le _

private theorem incompatible (i : Fin (d+1)) (v : Fin 3) (b c : Box (d+1)) :
    tag i v b * (flag i c - tag i v c) + tag i v c * (flag i b - tag i v b) ≤ miss b c := by
  by_cases l : live b c
  · obtain ⟨t,u⟩ := l
    unfold inter at u
    rw [selectAt b t i,selectAt c t i] at u
    have t1 : (axis b i).hit (axis t i) ≠ 0 := by intro z;rw [z,Nat.zero_mul,Nat.zero_mul] at u;contradiction
    have t2 : (axis c i).hit (axis t i) ≠ 0 := by intro z;rw [z,Nat.zero_mul,Nat.mul_zero] at u;contradiction
    have e (x : Fin 3) (a f : Side) (v : Fin 3) (h1 : a.hit x ≠ 0) (h2 : f.hit x ≠ 0) :
        (if a=.one v then 1 else 0)*(2-size f-(if f=.one v then 1 else 0)) +
        (if f=.one v then 1 else 0)*(2-size a-(if a=.one v then 1 else 0)) ≤ 0 := by
      cases a with
      | one j | omitOne j =>
        cases f with
        | one k | omitOne k => revert j k x v;decide
    exact Nat.le_trans (e _ _ _ v t1 t2) (Nat.zero_le _)
  have a := tagLe i v b;have c' := tagLe i v c
  have z (x : Box (d+1)) : flag i x ≤ 1 := by
    unfold flag;have := Flare.sizes (axis x i);omega
  rw [miss,ite_eq_right l]
  have := z b;have := z c
  rcases (show tag i v b=0 ∨ tag i v b=1 by omega) with u|u <;>
    rcases (show tag i v c=0 ∨ tag i v c=1 by omega) with w|w <;>
    rw [u,w] <;> simp <;> omega

theorem crossPrice (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    let a := total A (tag i v)
    2*a*(total A (flag i)-a)+2*CometInd.edges A+A.length ≤ A.length*A.length := by
  let f := fun b => flag i b - tag i v b
  have u : total A f + total A (tag i v) = total A (flag i) := by
    rw [←total_plus]
    exact congrArg (total A) (funext (fun b => Nat.sub_add_cancel (tagLe i v b)))
  have c := total_le A _ _ (fun b _ => total_le A _ _ (fun c _ => incompatible i v b c))
  change total A (fun b => total A (fun c => tag i v b*f c+tag i v c*f b)) ≤ _ at c
  have z (b c) : tag i v c*f b = f b*tag i v c := Nat.mul_comm _ _
  simp only [total_plus] at c
  have v1 (b) : total A (fun c => tag i v b*f c) = total A f*tag i v b := by rw [total_scale,Nat.mul_comm]
  have v2 (b) : total A (fun c => tag i v c*f b) = total A (tag i v)*f b := by
    rw [funext (z b),total_scale,Nat.mul_comm]
  rw [funext v1,funext v2,total_scale,total_scale] at c
  have := missing A
  dsimp only
  rw [show total A (flag i)-total A (tag i v)=total A f by omega]
  grind

end Ternary.Kite
