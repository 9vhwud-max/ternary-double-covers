import Ternary.LarchLift
import Ternary.Repair
import Ternary.ActiveFiveMixed

/-! Repair costs for all axes in dimension nine, and a lifted exact/modular recursion. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

open Active

theorem nine_repair {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    523 ≤ L.length + R.length := by
  have := repair_bound (fun _ => lower8) (fun _ => Modular.eight_integer) h hr
  omega

theorem repair_necessary {L : List (Box 9)} (h : Double L) (v : L.length < 512)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    12 ≤ R.length ∧ (L.length = 496 → 27 ≤ R.length) := by
  have := nine_repair h hr
  omega

theorem at_most_eight {d : Nat} {L : List (Box d)} (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    cascade 248 266 (d-8) ≤ L.length := by
  apply mixed_mask (fun _ => Modular.eight_integer) (fun _ => lower8) h mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

theorem ten_axes {L : List (Box 10)} (h : Double L) (mask : Word Bool 10)
    (size : marked mask ≤ 8) (off : ∀ i, axis mask i = false → inactive L i) :
    1033 ≤ L.length :=
  at_most_eight h mask size (by decide) off

end Ternary.Larch
