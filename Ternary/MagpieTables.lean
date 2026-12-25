import Ternary.MagpieCharges

/-! Only six capped weights are needed for both the wedge and triangle tables. -/
namespace Ternary.Magpie
open Lower Chart
set_option maxHeartbeats 930000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

theorem pay_wedge {p r : Nat} (a : 0<p) (b : 0<r) (t : Nat) :
    wage p r t+charge p r+charge r p ≤ pot p+pot r+offset p r+offset r p+2*t := by
  have test : ∀ i j : Fin 6, 0<i.val → 0<j.val →
      2*((i.val+j.val)/3)+charge i j+charge j i≤pot i+pot j+offset i j+offset j i :=
    by decide
  have u := clipped p; have v := clipped r
  have z := test (cap p) (cap r) (by simp only [cap]; split <;> omega) (by simp only [cap]; split <;> omega)
  rw [clip_charge,clip_charge,clip_offset,clip_offset] at z
  unfold wage; omega

theorem pay_triangle (p q r : Nat) :
    charge p q+charge q p+charge p r+charge r p+charge q r+charge r q≤
      pot p+pot q+pot r := by
  have test : ∀ i j k : Fin 6,
      charge i j+charge j i+charge i k+charge k i+charge j k+charge k j≤
      pot i+pot j+pot k := by decide
  have z := test (cap p) (cap q) (cap r)
  simp only [clip_charge] at z
  have := (clipped p).1; have := (clipped q).1; have := (clipped r).1; omega

end Ternary.Magpie
