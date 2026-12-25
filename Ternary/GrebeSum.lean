import Ternary.GrebeWalk

/-! After summing by box, change the order to pay the full squares and the wide lines. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt quota collect spend factor)
def bill (L : List (Box d)) (c : Window d) :=
  tax L c*(units L c).length
def bank (L : List (Box d)) (f : Nat → Nat → Nat) (c : Window d) :=
  total (units L c) (fun b => f (pairs b) (stars c))

theorem total_bill (P Q : Nat) (h : Double L) :
    117*census P Q (bill L) + 384*census P Q (bank L (minor d)) ≤
    384*census P Q (bank L (major d)) := by
  have he := total_le _ _ _ (fun b hb => pay P Q h (b:=b) hb)
  have hr := reverse_moves P Q h
  have ht := Drake.circulation P Q h
  rw [total_plus,total_scale,walk_total P Q L (claim L),
    walk_total P Q L (limit L)] at he
  unfold claim limit at he
  unfold bill bank
  simp only [total_scale,total_plus,total_const,census_add,census_mul] at hr he ⊢
  omega

end Ternary.Grebe
