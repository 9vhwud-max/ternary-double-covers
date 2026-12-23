import Ternary.PineBinomial
import Ternary.PinePeak

/-! Polynomial certificates for the two sides of the envelope. Put d=2r+n. -/
namespace Ternary.Chart.Pine
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

def first (d k : Nat) :=
  61560*(d+5)*(d+15) + (d+19)*(240*((3*(d+5)+5)^2+6*(3*(d+5)+5)*k+36*k^2))
def second (d k : Nat) :=
  61560*(d+5)*(d+15) + (d+19)*(17100*k^2)
def limit (d : Nat) := 2160*(d+5)*(d+15)*(3*d+44)
def price (d k : Nat) := 61560*(d+5)*(d+15) + (d+19)*clipped (d+5) k
def factor (d : Nat) := (d+15)*(d+17)

def east (x d r n : Nat) : Prop :=
  x*factor d*(24*(d+15)^4) + limit d*(factor d+r)*upLoss (d+15) n ≤
    limit d*(factor d+r)*up (d+15) n
def west (x d r n : Nat) : Prop :=
  x*factor d*(120*(d+17)^5) + limit d*(factor d+r)*downLoss (d+17) n ≤
    limit d*(factor d+r)*down (d+17) n

theorem right_first (r n : Nat) : east (first (2*r+n) (r+n)) (2*r+n) r n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
    unfold east first limit factor upLoss up
    grind

theorem right_second (r n : Nat) : east (second (2*r+n) (r+n)) (2*r+n) r n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 =>
    unfold east second limit factor upLoss up
    grind

private theorem right_price (r n : Nat) : east (price (2*r+n) (r+n)) (2*r+n) r n := by
  have ha := right_first r n
  have hb := right_second r n
  by_cases hx : r+n = 0
  · have hr : r = 0 := by omega
    have hn : n = 0 := by omega
    subst r n
    unfold east
    decide +kernel
  unfold price clipped roof
  rw [ite_eq_right hx]
  rcases Nat.le_total (240*((3*(2*r+n+5)+5)^2+6*(3*(2*r+n+5)+5)*(r+n)+36*(r+n)^2))
      (17100*(r+n)^2) with h|h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

private theorem left_one : ∀ n : Fin 32,
    west (first (2*1+n.val) 1) (2*1+n.val) 1 n.val := by
  unfold west
  decide +kernel

theorem left_first (r n : Nat) (hr : 0 < r) :
    west (first (2*r+n) r) (2*r+n) r n := by
  by_cases h : 2 ≤ r
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    unfold west first limit factor downLoss down
    grind
  have he : r = 1 := by omega
  subst r
  by_cases hn : 32 ≤ n
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold west first limit factor downLoss down
    grind
  exact left_one ⟨n,by omega⟩

private theorem left_price (r n : Nat) : west (price (2*r+n) r) (2*r+n) r n := by
  by_cases hz : r = 0
  · subst r
    simp only [price,clipped,ite_true,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    unfold west limit factor downLoss down
    grind
  have hm : 17100*r^2 ≤
      240*((3*(2*r+n+5)+5)^2+6*(3*(2*r+n+5)+5)*r+36*r^2) := by grind
  unfold price clipped roof
  rw [ite_eq_right hz, Nat.max_eq_left hm]
  exact left_first r n (by omega)

theorem right_power (r n : Nat) :
    let d := 2*r+n
    price d (r+n) * factor d * (d+15)^n ≤
      limit d * (factor d+r) * (d+16)^n :=
  forward (Nat.succ_pos _) (right_price r n)

theorem left_power (r n : Nat) :
    let d := 2*r+n
    price d r * factor d * (d+17)^n ≤
      limit d * (factor d+r) * (d+16)^n :=
  backward (q:=2*r+n+16) (left_price r n)

end Ternary.Chart.Pine
