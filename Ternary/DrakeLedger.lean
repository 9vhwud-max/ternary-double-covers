import Ternary.DrakeClip

/-! Cancellation of the horizontal sums before evaluating the vertical charge. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
theorem invoice_sum (h : Double L) (c : Window d) :
    29*(45*(tilt c*(quota L c*(units L c).length)) +
      64*gains L c + 1440*total (units L c) (collect L c)) +
      1440*total (units L c) (fun b => minor d (pairs b) (stars c)) ≤
    1440*total (units L c) (fun b => major d (pairs b) (stars c)) +
      29*(64*losses L c+1440*total (units L c) (spend L c)) := by
  have hz := total_le _ _ _ (invoice h c)
  unfold gains losses
  simp only [total_scale,total_plus] at hz ⊢
  have he := total_const (units L c) (quota L c)
  rw [he] at hz
  grind

theorem total_bill (P Q : Nat) (h : Double L) :
    29*census P Q (fun c => tilt c*(quota L c*(units L c).length)) +
      32*census P Q (fun c => total (units L c) (fun b => minor d (pairs b) (stars c))) ≤
    32*census P Q (fun c => total (units L c) (fun b => major d (pairs b) (stars c))) := by
  have hu := census_mono P Q (invoice_sum h)
  simp only [census_add,census_mul] at hu
  have hm := moments P Q h
  have ht := circulation P Q h
  omega

end Ternary.Drake
