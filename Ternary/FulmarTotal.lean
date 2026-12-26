import Ternary.FulmarRounding

/-! A single tail box contributes its full unit to the census. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

theorem ordinary_total (A : List (Block j d)) :
    census 1 1 (ordinary A) = 2^d * (stack A).length := by
  rw [stack_len]
  unfold ordinary
  induction A with
  | nil => simp [census_const]
  | cons a A ih =>
    simp only [total_cons,census_add]
    have e : census 1 1 (fun w => mark w a.2*a.1.length)=2^d*a.1.length := by
      simp only [Nat.mul_comm _ a.1.length,census_mul,mark,unit_marks]
    rw [e,ih,Nat.mul_add]

theorem masks_total (M : List (Box (d+j))) :
    census 1 1 (masks (d:=d) j M) = 2^d * M.length := by
  unfold masks
  induction M with
  | nil => simp [census_const]
  | cons b M ih =>
    simp only [total_cons,census_add,List.length_cons]
    rw [ih,show census 1 1 (d:=d) (fun w => mark w (separate d j b).2) = 2^d
      from unit_marks _,Nat.mul_succ,Nat.add_comm]

theorem total_costAt (A : List (Block j d)) (M : List (Box (d+j))) :
    census 1 1 (costAt A M) = 2^d * ((stack A).length + M.length) := by
  unfold costAt
  rw [census_add,ordinary_total,masks_total,Nat.mul_add]

theorem base_cost (j d : Nat) :
    census 1 1 (d:=d) (fun _ => 2^j) = 2^d*2^(d+j) := by
  rw [census_const,show 1+3*1=2*2 by decide,Nat.mul_pow,Nat.pow_add]
  ac_rfl

end Ternary.Fulmar
