import Ternary.JadeDistMass
import Ternary.IrisTrim

/-! Only full-word distances at least two can pay the retained excess. -/
namespace Ternary.JadeDist
open Lower Chart DawnMix Beacon Active.Refine.Foot.Offset.Carrier SupportCode Iris
set_option maxHeartbeats 2800000
variable {d : Nat} {b : Box d} {A M L : List (Box d)}

def far (L : List (Box d)) := total L (fun b => total L (atFar b))

theorem fullMass (L : List (Box d)) :
    energy L = total L (fun b => total L (jointSize b)) := by
  have e (x : Window d) : Active.count L x * Active.count L x =
      total L (fun b => oddHit x b * total L (oddHit x)) := by
    simp only [Nat.mul_comm (oddHit x _) (total L _),total_scale,Active.count]
  rw [energy,funext e,census_total 1 1 L (fun x b => oddHit x b * total L (oddHit x))]
  apply congrArg (total L);funext b
  simp only [←total_scale]
  exact census_total 1 1 L (fun x c => oddHit x b * oddHit x c)

theorem retained (h : Tight A M) (p : ∀ b ∈ L, b ∈ A++M) (n : L.Nodup) :
    2*energy L ≤ 3*2^d*L.length + 2*far L := by
  have e (b) (u : b ∈ L) : 2*total L (jointSize b) ≤ 3*2^d + 2*total L (atFar b) := by
    have := first h p n (p b u)
    have := diagonal n b; rw [row];omega
  have s := total_le L _ _ e
  simp only [total_scale,total_plus,total_const] at s
  rw [fullMass,Nat.mul_assoc 3];exact s

theorem maskRow (h : Tight A M) (p : b ∈ M) :
    total (A++M) (atOne b) = 0 := by
  have s : total (A++M) (atOne b) ≤ total (A++M) (fun _ => 0) := by
    apply total_le;intro c v
    apply Nat.le_of_not_gt;intro a
    have t : Edge b c := by unfold atOne at a;split at a
                            · exact ⟨by assumption,a⟩
                            · omega
    have z := (ordinary h (List.mem_append.mpr (Or.inr p)) v t).1
    exact (List.nodup_append.mp (unique h.1)).2.2 b z b p rfl
  rw [total_const,Nat.zero_mul] at s;omega

theorem sharper (h : Tight A M) :
    2*energy (A++M) ≤ 2^d*(3*A.length+2*M.length) + 2*far (A++M) := by
  let L := A++M
  have n : L.Nodup := unique h.1
  have m := total_le M (fun b => total L (atOne b)) (fun _ => 0) (fun b p =>
    Nat.le_of_eq (maskRow h p))
  rw [total_const,Nat.zero_mul] at m
  have a := total_le A _ _ (fun b (u : b ∈ A) =>
    first h (fun c v => v) n (List.mem_append.mpr (Or.inl u)))
  rw [total_scale,total_const] at a
  have k := total_le L _ _ (fun b _ => diagonal n b)
  rw [total_const,show L.length = A.length+M.length by simp [L]] at k
  have e (f : Box d → Nat) : total L f = total A f + total M f := by simp [L,total]
  have z : energy L = total L (fun b => total L (atZero b)) +
      (total A (fun b => total L (atOne b)) + total M (fun b => total L (atOne b))) +
      far L := by
    rw [fullMass,←e,far,←total_plus,←total_plus]
    exact congrArg (total L) (funext (fun b => row b L))
  change 2*energy L ≤ _ + 2*far L
  grind

theorem remote (h : Tight A M) : 2^d*A.length ≤ 2*far A := by
  have q := total_le A _ _ (fun b p => pressure h p)
  rw [total_scale,total_const] at q
  exact q

variable {g : Nat} {B N W R S : List (Box (d+3))}

theorem trimmed (lo : Floor (d+2)) (h : Tight B N)
    (e : B.length+N.length+g=8*2^d) (t : IrisTrim.Trim B N W R S g)
    (k : Nat) (pos : 0<k) (loss : 8*2^d ≤ (8*k+4)*g) :
    (256*k+1)^(d/(4*k+1))*W.length^2 ≤
      (256*k)^(d/(4*k+1))*(3*2^(d+3)*W.length + 2*far W) := by
  have n := t.perm.nodup_iff.mp (unique h.1)
  have s : W.Nodup := (List.nodup_append.mp (List.nodup_append.mp n).1).1
  have p (b) (u : b ∈ W) : b ∈ B++N :=
    t.perm.mem_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl u))))
  have u := retained h p s
  have y := (prefixMass W []).1
  rw [List.append_nil] at y
  apply Nat.le_trans (IrisTrim.robust lo h.1.1 e t k pos loss)
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ y) u)

end Ternary.JadeDist
