import Ternary.FulmarHead

/-! Integer rounding is paid only on distinct active tail windows. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

variable {A : List (Block j d)} {M : List (Box (d+j))}

def present (A : List (Block j d)) (w : Window d) :=
  if active A w=0 then 0 else 1

def occupied (A : List (Block j d)) :=
  census 1 1 (present A)

theorem small_width (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (hj : j≤13) (w : Window d) :
    2^j ≤ costAt A M w := by
  by_cases e : active A w=0
  · exact empty_bound v h e
  have h1 := local_ineq v h (by omega) w
  have h2 : j*(j+31) ≤ 572 :=
    Nat.mul_le_mul (show j≤13 by omega) (show j+31≤44 by omega)
  omega

theorem rounding (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (hj : j≤21) (w : Window d) :
    2^j+active A w ≤ costAt A M w + j*(j+31)/288*present A w := by
  unfold present
  split
  · next e =>
    have := empty_bound v h e
    omega
  rw [Nat.mul_one]
  have := local_ineq v h hj w
  omega

theorem active_one (A : List (Block j d)) (w : Window d) :
    present A w ≤ active A w := by
  unfold present
  split <;> omega

theorem active_total (A : List (Block j d)) :
    census 1 1 (active A) = 2^d * A.length := by
  unfold active
  induction A with
  | nil => simp [census_const]
  | cons a A ih =>
    simp only [total_cons,census_add,List.length_cons]
    rw [ih,show census 1 1 (fun w => mark w a.2)=2^d from unit_marks _,Nat.mul_succ,
      Nat.add_comm]

theorem active_cap (A : List (Block j d)) :
    occupied A ≤ 2^d * A.length ∧ occupied A ≤ 2^d * 2^d := by
  constructor
  · rw [←active_total]; exact census_mono 1 1 (active_one A)
  have ht : occupied A ≤ census 1 1 (d:=d) (fun _ => 1) :=
    census_mono 1 1 (fun _ => by unfold present; split <;> decide)
  rw [census_const,Nat.one_mul,show 1+3*1=2*2 by decide,Nat.mul_pow] at ht
  exact ht

end Ternary.Fulmar
