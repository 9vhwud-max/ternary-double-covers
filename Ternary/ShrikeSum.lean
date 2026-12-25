import Ternary.ShrikeClip

/-! Global accounts for the three tariffs and the booked corners. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt collect spend factor)
noncomputable def bill (L : List (Box d)) (c : Window d) :=
  tax L c*(units L c).length
def bank (L : List (Box d)) (f : Nat → Nat → Nat) (c : Window d) :=
  total (units L c) (fun b => f (pairs b) (stars c))

theorem total_bill (P Q : Nat) (h : Double L) :
    census P Q (bill L) + 28800*census P Q (bank L (minor d)) ≤
    28800*census P Q (bank L (major d)) +
      806400*census P Q (fun c => total (units L c) (fun b => spark L b c)) := by
  have he := total_le _ _ _ (fun b hb => pay P Q h (b:=b) hb)
  have hr := reverse_moves P Q h
  have ht := Drake.circulation P Q h
  rw [total_plus,total_plus,total_scale,total_scale,walk_total P Q L (claim L),
    walk_total P Q L (limit L),walk_total P Q L (spark L)] at he
  unfold claim limit at he
  unfold bill bank
  simp only [total_scale,total_plus,total_const,census_add,census_mul] at hr he ⊢
  omega

/-- The transverse expense is covered by the 112d term, using Q ≤ P. -/
theorem accounts (P Q : Nat) (h : Double L) (q : Q≤P) :
    90*Q*census (d:=d) P Q tilt + P*census P Q (bank L (minor d)) ≤
      P*census P Q (bank L (major d)) := by
  have he (c : Window d) : bill L c =
      3375*(tilt c*(quota L c*(units L c).length)) +
      1296000*(tilt c*(units L c).length) + 3225600*d*(units L c).length := by
    unfold bill tax; grind
  have ht := total_bill P Q h
  rw [funext he,census_add,census_add,census_mul,census_mul,census_mul] at ht
  have hm := Nat.mul_le_mul_left P ht
  have hv := account P Q h q
  have hw := spark_total P Q h
  have := Nat.mul_le_mul_right (4*d*census P Q (fun c => (units L c).length)) q
  grind

end Ternary.Shrike
