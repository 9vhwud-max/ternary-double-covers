import Ternary.AukPin

/-! The twenty-four versus twenty-two obstruction in three directions. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {F : Map3} {x y z : Ink}

/-- The first axis is empty through the base point. Two different
transverse moves cannot both open a complete line on that axis. -/
theorem Book.block (h : Book F) (hx : ∀ i, F i y z=0)
    (hy : ∃ b, ∀ i, F i b z=1) (hz : ∃ c, ∀ i, F i y c=1) : False := by
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  have ey (i : Ink) : vert (pageX F i) z=2 := by
    have ht := (h.side i).ver b z
    have hu : vert (pageX F i) z ≤ pageX F i y z+2*1 :=
      upper3 _ (fun t => (h.side i).bit t z) y
    have hp := hx i; have hq := hb i
    simp only [pageX] at *
    omega
  have ez (i : Ink) : horiz (pageX F i) y=2 := by
    have ht := (h.side i).hor y c
    have hu := upper3 _ ((h.side i).bit y) z
    have hp := hx i; have hq := hc i
    simp only [pageX,horiz] at *
    omega
  have he (i : Ink) : 8 ≤ area (pageX F i) := by
    have ht := (h.side i).valid y z
    rw [ey i,ez i,show pageX F i y z=0 from hx i] at ht
    have := (h.side i).even
    omega
  have a := lower3 _ he
  rw [area_exchange] at a
  have ea : area (pageZ F z) = 6 := by
    have ht (i : Ink) : horiz (pageZ F z) i=2 := ey i
    simp [area,sum3,ht]
  have bnd : sum3 (fun z => area (pageZ F z)) ≤ area (pageZ F z) + 2*8 :=
    upper3 _ (fun t => (h.top t).cap) z
  simp only [sum3] at a bnd
  omega

end Ternary.Auk
