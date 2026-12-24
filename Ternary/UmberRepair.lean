import Ternary.UmberRange

/-! New nine-dimensional repair threshold and the eight-axis cascade. -/
namespace Ternary.Umber
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill Yarrow Larch
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

open Active

theorem nine_repair {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    533 ≤ L.length + R.length := by
  have := repair_bound (fun _ => Umber.lower8) (fun _ => Oak.lower8m) h hr
  omega

theorem repair_necessary {L : List (Box 9)} (h : Double L) (v : L.length < 512)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    22 ≤ R.length ∧ (L.length = 501 → 32 ≤ R.length) := by
  have := nine_repair h hr
  omega

theorem at_most_eight {d : Nat} {L : List (Box d)} (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    cascade 259 269 (d-8) ≤ L.length := by
  apply mixed_mask (fun _ => Oak.lower8m) (fun _ => Umber.lower8) h mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

end Ternary.Umber
