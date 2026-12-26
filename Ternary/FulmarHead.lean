import Ternary.FulmarSum

/-! Head price at a tail window, including the empty case. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

variable {A : List (Block j d)} {M : List (Box (d+j))}

theorem local_ineq (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (hj : j≤21) (w : Window d) :
    288*(2^j+active A w) ≤ 288*costAt A M w+j*(j+31) := by
  have hw : gross j 0 ≤ weighted 0 (left A w) + weighted 0 (right M w) := by
    rw [←weighted_add]
    exact census_mono 1 1 fun c =>
      Nat.le_mul_of_pos_right _ (odd_cover v h w c)
  have hl := left_bound v w
  have hr := right_bound hj M w
  have hz := gross_zero hj
  apply Nat.le_of_mul_le_mul_right _ (by exact Nat.pow_pos (by decide) : 0<2^j)
  unfold costAt
  grind

theorem empty_bound (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    {w : Window d} (he : active A w=0) :
    2^j ≤ costAt A M w := by
  have hu (c : Window j) : left A w c ≤ active A w := by
    apply total_le
    intro a _
    have hx : CometCore.load a.1 c ≤ 1 := by unfold CometCore.load; omega
    simpa using Nat.mul_le_mul_left (mark w a.2) hx
  have hm : census 1 1 (d:=j) (fun _ => 1) ≤ census 1 1 (right M w) := by
    exact census_mono 1 1 fun c => by
      have := odd_cover v h w c
      have := hu c
      omega
  have hx : census 1 1 (right M w) = 2^j*masks j M w := by
    unfold right masks
    clear h hm
    induction M with
    | nil => simp [census_const]
    | cons b M ih =>
      simp only [total_cons,census_add]
      have hb : census 1 1 (fun c => mark w (separate d j b).2 *
          mark c (separate d j b).1) = mark w (separate d j b).2 * 2^j := by
        rw [census_mul]
        exact congrArg _ (unit_marks _)
      rw [hb,ih,Nat.mul_add,Nat.mul_comm _ (2^j)]
  rw [census_const,Nat.one_mul,show 1+3*1=2*2 by decide,Nat.mul_pow,hx] at hm
  have := Nat.le_of_mul_le_mul_left hm (Nat.pow_pos (by decide))
  unfold costAt; omega

end Ternary.Fulmar
