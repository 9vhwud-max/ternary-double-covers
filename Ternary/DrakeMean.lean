import Ternary.DrakeLayers

/-! The global average tilt and the two signed parts of the bill. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
theorem tilt_total (P Q : Nat) (p : P=d+37) (q : Q=d+29) :
    d*(P+3*Q)^d ≤ census (d:=d) P Q tilt := by
  have ht := census_mono P Q (fun c : Window d =>
    show 2*d+6 ≤ tilt c + 4*stars c by unfold tilt; omega)
  rw [census_const,census_add,census_mul] at ht
  have he := mixLayer_total P Q (fun s => s) d
  change census P Q (d:=d) stars = _ at he
  rw [he] at ht
  have h1 := mix_one P (3*Q) d 0
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P+3*Q by omega)
  have := Nat.mul_le_mul_left (P+3*Q) ht
  have hx : 4*d*P ≤ (d+6)*(P+3*Q) := by subst P Q; grind
  have := Nat.mul_le_mul_right ((P+3*Q)^d) hx
  grind

def plus (d k s : Nat) := 348*(2*d+6) + major d k s

theorem receipts (P Q : Nat) (p : P=d+37) (q : Q=d+29) (h : Double L) :
    696*d*Q*(P+3*Q)^d +
      P*census P Q (fun c => total (units L c) (fun b => minor d (pairs b) (stars c))) ≤
    P*census P Q (fun c => total (units L c) (fun b => plus d (pairs b) (stars c))) := by
  have ht := Nat.mul_le_mul_left (768*Q) (tilt_total P Q p q)
  have hu := account P Q h (by omega)
  have hv := Nat.mul_le_mul_left P (total_bill P Q h)
  simp only [plus,total_plus,total_const,census_add,census_mul]
  grind

end Ternary.Drake
