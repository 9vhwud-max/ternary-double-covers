import Ternary.HaloAxis

/-! It is enough to test average prices of faces of the given list,
rather than to assume a floor for the whole preceding dimension. -/
namespace Ternary.KiteCore
open Lower Chart DawnMix HaloAxis EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))}

def Local (A M : List (Box (d+1))) :=
  ∀ i, total A (flag i) + total M (flag i) + 3*2^d ≤ 2*(A.length+M.length)

theorem faces (lo : ∀ i v, 2^d ≤ (restrictList A i v).length+(restrictList M i v).length) :
    Local A M := by
  intro i
  have cost (L : List (Box (d+1))) :
      total L (flag i) + tri (fun v => (restrictList L i v).length) = 2*L.length := by
    have e (v : I) : (restrictList L i v).length = total L (fun b => (axis b i).hit v) := by
      simpa only [total_const,Nat.one_mul,Nat.mul_one] using
        restrict_total L i v (fun _ => 1)
    simp only [tri,e,←total_plus]
    rw [←total_const]
    apply congrArg (total L);funext b
    have := Flare.sizes (axis b i);unfold flag;simp only [size,tri] at *;omega
  have := cost A;have := cost M
  have b (v) := lo i v
  have := b 0;have := b 1;have := b 2
  simp only [tri] at *;omega


theorem fromFloor (h : Mixed A M) (lo : Floor d) : Local A M := fun i => charge lo h i

theorem localSlot (lo : Local A M) (h : Mixed A M) (i : Fin (d+1))
    {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    12*2^d*g + 5*2^d*total A (flag i) ≤
      2*2^d*A.length + 6*census 1 1 (blocked A i) := by
  have u := census_mono 1 1 (fun x => (localPrice h i x).2)
  simp only [census_add,census_mul,census_const,(counts A i).1,(counts A i).2,(counts M i).2,
    show 1+3*1=2*2 by rfl,Nat.mul_pow] at u
  have b := Nat.mul_le_mul_left (2^d) (lo i)
  rw [Nat.pow_succ] at e
  have := congrArg (fun n => n*2^d) e
  grind


end Ternary.KiteCore
