import Ternary.RailDemand

/-! Decompose higher ranks inside a four-set by their exact support. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

def quad (L : List (Box d)) (i j k l : Fin d) := total L (top i j k l)

theorem top12 (i j k l : Fin d) : top i j k l=top j i k l := by
  funext b; unfold top; grind

theorem top23 (i j k l : Fin d) : top i j k l=top i k j l := by
  funext b; unfold top; grind

theorem top34 (i j k l : Fin d) : top i j k l=top i j l k := by
  funext b; unfold top; grind

theorem dense4 (i j k l : Fin d) :
    Thick (top i j k l) i ∧ Thick (top i j k l) j ∧
    Thick (top i j k l) k ∧ Thick (top i j k l) l := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro b e <;> unfold top at e <;> grind

theorem cube_narrow (a : Four i j k l) : Narrow (cube i j k) l := by
  intro b e; have := four_wide a b
  unfold width at *; unfold cube at e; grind

def frame (i j k l : Fin d) (b : Box d) :=
  if pairs b≤2 then 0 else planar4 i j k l b

theorem frame_eq (a : Four i j k l) :
    frame i j k l = fun b => cube i j k b + late i j k l b := by
  funext b
  have := four_wide a b
  have := wide_bit b i; have := wide_bit b j; have := wide_bit b k
  unfold frame cube late planar4 strand residual width at *
  rcases wide_bit b l with x|x <;> simp only [x] at * <;> grind

set_option maxHeartbeats 2400000 in
theorem late_eq (a : Four i j k l) :
    late i j k l = fun b => cube i j l b+cube i k l b+cube j k l b+top i j k l b := by
  funext b
  have := four_wide a b
  unfold late cube top strand residual width at *
  rcases wide_bit b l with x|x <;> rcases wide_bit b i with y|y <;>
    rcases wide_bit b j with z|z <;> rcases wide_bit b k with w|w <;>
    simp only [x,y,z,w] at * <;> grind

theorem empty_cube (z : count L i j k=0) (hb : b ∈ L) : cube i j k b=0 :=
  Nat.eq_zero_of_le_zero (Nat.le_trans (term hb (cube i j k)) (Nat.le_of_eq z))

theorem only_top (a : Four i j k l) (z : sources L i j k l=0) :
    ∀ b ∈ L, late i j k l b=top i j k l b := by
  intro b hb
  unfold sources at z
  rw [late_eq a]
  simp only [empty_cube (L:=L) (i:=i) (j:=j) (k:=l) (by omega) hb,
    empty_cube (L:=L) (i:=i) (j:=k) (k:=l) (by omega) hb,
    empty_cube (L:=L) (i:=j) (j:=k) (k:=l) (by omega) hb,Nat.zero_add]

theorem Early.new_even (H : Early L) (h : Double L) (a : Four i j k l)
    (e : ∀ b ∈ L, frame i j k l b=F b) (v w u x : Z) :
    cells L (tap F l x) i j k v w u%2=0 := by
  have r : cells L (tap F l x) i j k v w u = cells L (tap (frame i j k l) l x) i j k v w u := by
    unfold cells face tap
    apply same; intro b hb; rw [e b hb]
  rw [r]; exact H.quadrant h a v w u x

end Ternary.Rail
