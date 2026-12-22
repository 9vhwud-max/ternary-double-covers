import Ternary.HaloAxisLocal

/-! Conservation of one-axis prices over all projections. -/
namespace Ternary.HaloAxis
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+1))}

theorem charge (lo : Floor d) (h : Mixed A M) (i : Fin (d+1)) :
    total A (flag i) + total M (flag i) + 3*2^d ≤ 2*(A.length+M.length) := by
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
  have b (v) := lo _ _ (sliceMixed h i v)
  have := b 0;have := b 1;have := b 2
  simp only [tri] at *;omega

private theorem constant (n a : Nat) : sumI (fun _ : Fin n => a) = n*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,ih,Nat.succ_mul,Nat.add_comm]


theorem counts (L : List (Box (d+1))) (i : Fin (d+1)) :
    census 1 1 (K L i) = 2^d*L.length ∧
    census 1 1 (R L i) = 2^d*total L (flag i) := by
  unfold K R
  induction L with
  | nil => simp [census_const]
  | cons b L ih =>
    simp only [total_cons,census_add,census_mul,List.length_cons,ih]
    rw [show census 1 1 (fun x => traceAt i x b%2) = 2^d from odd_count (shrink b i)]
    constructor <;> grind

theorem slot (lo : Floor d) (h : Mixed A M) (i : Fin (d+1))
    {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    12*2^d*g + 5*2^d*total A (flag i) ≤
      2*2^d*A.length + 6*census 1 1 (blocked A i) := by
  have u := census_mono 1 1 (fun x => (localPrice h i x).2)
  simp only [census_add,census_mul,census_const,(counts A i).1,(counts A i).2,(counts M i).2,
    show 1+3*1=2*2 by rfl,Nat.mul_pow] at u
  have b := Nat.mul_le_mul_left (2^d) (charge lo h i)
  rw [Nat.pow_succ] at e
  have := congrArg (fun n => n*2^d) e
  grind

def debt (L : List (Box (d+1))) := sumI (fun i => census 1 1 (blocked L i))

theorem allFlags (L : List (Box (d+1))) :
    sumI (fun i => total L (flag i)) = total L (fun b => d+1-pairs b) := by
  rw [sumI_swap]
  apply congrArg (total L);funext b
  have e (i : Fin (d+1)) : flag i b + isPair (axis b i) = 1 := by
    unfold flag
    have : size (axis b i) = 1 + isPair (axis b i) := side_mass (axis b i)
    have := Flare.sizes (axis b i);omega
  have q := congrArg sumI (funext e)
  rw [sumI_add,sumI_pairs,constant] at q
  omega

theorem global (lo : Floor d) (h : Mixed A M)
    {g : Nat} (e : A.length+M.length+g=2^(d+1)) :
    12*(d+1)*2^d*g + 5*2^d*total A (fun b => d+1-pairs b) ≤
      2*(d+1)*2^d*A.length + 6*debt A := by
  have u := sumI_mono (fun i => slot lo h i e)
  rw [sumI_add,sumI_add,constant,constant,sumI_mul,sumI_mul,allFlags] at u
  unfold debt
  grind

end Ternary.HaloAxis
