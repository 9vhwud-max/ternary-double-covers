import Ternary.WagtailCells

/-! Exact row decomposition and total cost of the nine cells. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

def line (j : Fin d) (b : Box d) := if pairs b = 1 then wide b j else 0

def packet (i j k : Fin d) (b : Box d) := pair i j b + cube i j k b

theorem packet_swap (i j k : Fin d) : packet i j k = packet j i k := by
  unfold packet; rw [pair_flip i j,cube12 i j]

theorem packet_i (p : packet i j k b ≠ 0) : wide b i = 1 := by
  unfold packet pair cube at p; grind

theorem incidence (L : List (Box d)) (D : Distinct i j k) (v w : Z) :
    row L i k j v w = face L (line j) i k v w + face L (pair j k) i k v w +
      face L (packet i j k) i k v w := by
  rw [← face_add,← face_add]
  apply same; intro b _
  rw [ite_eq_right (show ¬(j=i ∨ j=k) from fun e => e.elim D.1.symm D.2.2)]
  have := wide3 b D.1 D.2.1 D.2.2
  unfold packet pair cube line
  rcases wide_bit b j with p|p <;> rcases wide_bit b i with q|q <;>
    rcases wide_bit b k with r|r <;> simp only [p,q,r] <;> grind

theorem line_total (L : List (Box d)) (j : Fin d) : total L (line j) = Xi L j := rfl

theorem face_mass (L : List (Box d)) (F : Box d → Nat) (i k : Fin d)
    (r t : Nat) (a : ∀ b, F b ≠ 0 → wide b i = r) (c : ∀ b, F b ≠ 0 → wide b k = t) :
    sum3 (fun w => sum3 (fun v => face L F i k v w)) = (1+r)*((1+t)*total L F) := by
  have h (w : Z) : sum3 (fun v => face L F i k v w) = (1+r)*freqAt L F k w := by
    simp only [face_flip (i:=i) (k:=k)]
    exact face_sum L F k i w r a
  simp only [h]
  rw [← mass_at L F k t c]
  simp only [sum3,Nat.mul_add]

theorem sum3_add (f g : Z → Nat) :
    sum3 (fun v => f v + g v) = sum3 f + sum3 g := by simp only [sum3]; omega

theorem row_mass (L : List (Box d)) (D : Distinct i j k) :
    sum3 (fun w => sum3 (fun v => row L i k j v w)) =
      Xi L j + 2*Xij L i j + 2*Xij L j k + 4*count L i j k := by
  have z (x : Box d) (p : line j x ≠ 0) : wide x i = 0 ∧ wide x k = 0 := by
    have := wide3 x D.1 D.2.1 D.2.2
    unfold line at p; split at p <;> omega
  have p (x : Box d) (r : pair i j x ≠ 0) : wide x i = 1 := by unfold pair at r; grind
  have q (x : Box d) (r : pair j k x ≠ 0) : wide x k = 1 := by unfold pair at r; grind
  have pp (i j k : Fin d) : packet i j k = fun x => pair i j x + cube i j k x := rfl
  simp only [incidence L D,pp,face_add,sum3_add]
  rw [face_mass L (line j) i k 0 0 (fun x h => (z x h).1) (fun x h => (z x h).2),
    face_mass L (pair j k) i k 0 1 (fun _ => pair_out D.1.symm D.2.1.symm D.2.2) q,
    face_mass L (pair i j) i k 1 0 p (fun _ => pair_out D.2.1 D.2.2 D.1),
    face_mass L (cube i j k) i k 1 1 (fun _ => cube_first) (fun _ => cube_third),
    line_total,Sora.pair_total L D.1,Sora.pair_total L D.2.2]
  unfold count; omega

theorem all_cost (H : Hub L s o) (D : Distinct i j k) (q : Xij L i k = 0) :
    3*cells L s o i j k ≤ Xi L j + 2*Xij L i j + 2*Xij L j k + 4*count L i j k := by
  rw [← row_mass L D]
  have := col_cost H D q 0; have := col_cost H D q 1; have := col_cost H D q 2
  simp only [cells,sum3] at *; omega

end Ternary.Wagtail
