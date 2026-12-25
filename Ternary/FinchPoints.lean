import Ternary.FinchCapacity

/-! An exact point incidence identity across nine simultaneous sections. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

def point (x : Box d) := if pairs x=0 then 1 else 0

theorem points_split (L : List (Box d)) (ik : i≠k) (v w : Z) :
    points L i k v w = face L point i k v w + face L (line i) i k v w +
      face L (line k) i k v w + face L (pair i k) i k v w := by
  rw [← face_add,← face_add,← face_add]
  apply same; intro x _
  have := wide2 x ik
  unfold point pair line
  rcases wide_bit x i with p|p <;> rcases wide_bit x k with q|q <;>
    simp only [p,q] <;> grind

theorem points_mass (L : List (Box d)) (ik : i≠k) :
    sum3 (fun w => sum3 (fun v => points L i k v w)) =
      C L 0 + 2*Xi L i + 2*Xi L k + 4*Xij L i k := by
  have h (x : Box d) := wide2 x ik
  have a (x : Box d) (p : point x ≠ 0) : wide x i = 0 ∧ wide x k = 0 := by
    have := h x
    unfold point at p; split at p <;> omega
  have e {j : Fin d} (x : Box d) (p : line j x ≠ 0) : wide x j = 1 ∧ pairs x = 1 := by
    have := wide_bit x j; unfold line at p; split at p <;> omega
  have b (x : Box d) (p : line i x ≠ 0) : wide x k = 0 := by
    have := h x; have := e x p; omega
  have c (x : Box d) (p : line k x ≠ 0) : wide x i = 0 := by
    have := h x; have := e x p; omega
  have f (x : Box d) (p : pair i k x ≠ 0) : wide x i=1 ∧ wide x k=1 := by
    unfold pair at p; grind
  have t : total L point = C L 0 := rfl
  simp only [points_split L ik,sum3_add]
  rw [face_mass L point i k 0 0 (fun x p => (a x p).1) (fun x p => (a x p).2),
    face_mass L (line i) i k 1 0 (fun x p => (e x p).1) b,
    face_mass L (line k) i k 0 1 c (fun x p => (e x p).1),
    face_mass L (pair i k) i k 1 1 (fun x p => (f x p).1) (fun x p => (f x p).2),
    t,line_total,line_total,Sora.pair_total L ik]
  omega

end Ternary.Finch
