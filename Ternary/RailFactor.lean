import Ternary.RailMass

/-! Counting point contributions exactly by pair support. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

open Wagtail (line line_total)
open Finch (point)

set_option maxHeartbeats 3200000 in
theorem positions (L : List (Box d)) (a : Distinct i j k) :
    tray L (planar i j k) i j k=C L 0+2*Xi L i+2*Xi L j+2*Xi L k+
    4*Xij L i j+4*Xij L i k+4*Xij L j k+8*count L i j k := by
  have p : C L 0=total L point := rfl
  rw [tray_formula,p,←line_total,←line_total,←line_total,
      ← Sora.pair_total L a.1,← Sora.pair_total L a.2.1,← Sora.pair_total L a.2.2]
  unfold count
  simp only [← total_scale,← total_plus]
  apply same; intro b _
  have y := wide3 b a.1 a.2.1 a.2.2
  unfold planar width point line pair cube
  rcases wide_bit b i with h|h <;> rcases wide_bit b j with g|g <;>
    rcases wide_bit b k with f|f <;> simp only [h,g,f] at y ⊢ <;> grind

def strand (i j k l : Fin d) (b : Box d) := residual i j k b * wide b l

theorem three_split (L : List (Box d)) (F G P : Box d → Nat) (i j k : Fin d) :
    ink L (fun b => F b+G b+P b) i j k ≤ ink L F i j k+ink L G i j k+ink L P i j k :=
  Nat.le_trans (ink_cap L (fun b => F b+G b) P i j k)
    (Nat.add_le_add_right (ink_cap L F G i j k) _)

end Ternary.Rail
