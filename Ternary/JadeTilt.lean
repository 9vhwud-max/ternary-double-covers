import Ternary.IrisTrim
import Ternary.JadeSliceFace
import Ternary.JadePoint
import Ternary.HaloVolWidth

/-! Transfer from point volume to a mask-only tilted moment. -/
namespace Ternary.Jade
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip HaloTilt JadeSlice
set_option maxHeartbeats 3500000
variable {d g : Nat} {A M W R N : List (Box (d+3))}

def width (A : List (Box (d+3))) := total A (fun b => pairs (tail b))

theorem under (u : Nat) (a : weight A < 2^u*A.length) : width A < u*A.length := by
  have p (b : Box (d+3)) :
      2^u*(1+pairs (tail b)) ≤ 2^u*u + 2^pairs (tail b) := by
    have := HaloWidth.tangent u (pairs (tail b))
    rw [Nat.mul_add (2^u) (1+_)] at this
    omega
  have v := total_le A _ _ (fun b _ => p b)
  simp only [total_scale,total_plus,total_const,Nat.one_mul] at v
  unfold width
  unfold weight at a
  apply Classical.byContradiction;intro no
  have := Nat.mul_le_mul_left (2^u) (Nat.le_of_not_gt no)
  grind

structure Peel (M W R N : List (Box (d+3))) : Prop where
  perm : M.Perm (W++R++N)
  narrow : ∀ b ∈ N, 2*pairs (tail b) ≤ d

private theorem unpack (L : List (Box (d+3))) :
    massTail L = d*L.length + width L := by
  simp only [massTail,total_plus,total_const,width]

theorem shift (lo : Floor (d+2)) (h : Mixed A M)
    (e : A.length+M.length+g=8*2^d) (t : Peel M W R N)
    {r : Fin d → Fin 3 → Nat} (v : Valid A M r) {z : Nat}
    (b : d*(z+R.length)+2*width A ≤ 3*d*g+2*savings r+d*A.length) :
    3*d*W.length+d*z ≤ 2*massTail W := by
  have a := t.perm.length_eq
  simp only [List.length_append] at a
  have f : massTail M = massTail W + massTail R + massTail N := by
    have f : massTail M = massTail (W++R++N) := IrisTrim.permTotal t.perm _
    simpa [massTail,total,Nat.add_assoc] using f
  have j : massTail R ≤ (d+d)*R.length := by
    rw [←total_const];apply total_le;intro c _
    exact Nat.add_le_add_left (pairs_le _) _
  have n : 2*massTail N ≤ 3*d*N.length := by
    unfold massTail;rw [←total_scale,←total_const]
    apply total_le;intro c hc;have := t.narrow c hc;omega
  have c := axes lo h v
  rw [Nat.pow_add,unpack A] at c
  have := congrArg (fun m => d*m) e
  have := congrArg (fun m => d*m) a
  grind

theorem concentration {z : Nat} (dp : 0 < d)
    (l : 3*d*W.length+d*z ≤ 2*massTail W)
    (k : Nat) (pos : 0 < k) (m : W.length ≤ (4*k+1)*z) :
    z ≤ W.length ∧ (256*k+1)^(d/(4*k+1))*W.length^2 ≤
      2*(256*k)^(d/(4*k+1))*overlapMass W [] := by
  have pMoment : 4*census 1 1 (fun x => stars x*qty W [] x)+d*z*2^d ≤ d*2^d*W.length := by
    have a := tailMoment W
    have := Nat.mul_le_mul_left (2^d) l
    simp only [qty,data,marked,total_nil,Nat.add_zero] at a ⊢
    grind
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos dp (Nat.two_pow_pos d))
    grind
  let j := d/(4*k+1)
  let r := d%(4*k+1)
  have eq : (4*k+1)*j+r=d := Nat.div_add_mod _ _
  have sr : r<4*k+1 := Nat.mod_lt _ (by omega)
  have p : k*j+r ≤ d := by grind
  have v : d*W.length ≤ 4*(k*j+r)*W.length + d*z := by
    have := Nat.mul_le_mul_left j m
    have := congrArg (fun u => u*W.length) eq
    have := congrArg (fun u => u*z) eq
    grind
  have c : census 1 1 (fun x => stars x * qty W [] x) ≤ (k*j+r)*(2^d*(W.length+([] : List (Box (d+3))).length)) := by
    have := pMoment
    have := Nat.mul_le_mul_right (2^d) v
    simp only [List.length_nil,Nat.add_zero];grind
  have f := IrisTrim.geometric W [] (a:=64*k+1) (b:=64*k) (by omega) (by omega) p c
  simp only [List.length_nil,Nat.add_zero] at f
  have a := scale k j r pos (by omega)
  rw [eq] at a
  have mult := Nat.mul_le_mul_left ((W.length)^2) a
  have u := Nat.mul_le_mul_left (2*(256*k)^j) f
  have pp : 0 < base k := by unfold base;grind
  change (256*k+1)^j*(W.length)^2 ≤ 2*(256*k)^j*overlapMass W []
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (base k)^d from Nat.pow_pos pp)
  unfold base at mult ⊢
  grind



end Ternary.Jade
