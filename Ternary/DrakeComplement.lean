import Ternary.DrakeRefund

/-! Budget the edges with a singleton side before shifting transverse counts. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
theorem pair_complement (E : List (Box d)) (j : Fin d) :
    total E (fun b => isPair (axis b j)) +
    total E (fun b => 1-isPair (axis b j))=E.length := by
  induction E with
  | nil => rfl
  | cons b E ih =>
    simp only [total_cons,List.length_cons]
    have ht : isPair (axis b j)≤1 := by cases axis b j <;> simp [isPair]
    omega

theorem other_cap (E : List (Box d)) (i j : Fin d) (v : Fin 3)
    (ep : ∀ b ∈ E, isPair (axis b i)=1) :
    (sliceEdges E i v).length + total E (fun b => isPair (axis b j)) ≤
      E.length + total (sliceEdges E i v) (fun b => isPair (axis b j)) := by
  have := (weighted_degrees E i ep (fun b => 1-isPair (axis b j))).2 v
  have := pair_complement E j
  have := pair_complement (sliceEdges E i v) j
  omega

theorem along (h : Double L) (c : Window d) (i j : Fin d)
    (hne : i ≠ j) (hi : axis c i = none) (hz : units L c = [])
    (ho : (edges L c i).length % 2 = 1) (hw : (edges L c i).length ≠ 3) :
    sum3 (fun v => unpaid (units L (child c i v)).length (live L (child c i v) j)) ≤
    sum3 (fun v => refund (live L (child c i v) j)
      (slots L (child c i v) j)) := by
  have ha (v : Fin 3) := slot_all L (child c i v) j
  have ep := edge_pair L c i
  have ev := even_degrees h c hz i hi
  have eb := degree_bounds _ _ ep ev ho
  obtain ⟨ht,hp⟩ := weighted_degrees _ _ ep (fun b => isPair (axis b j))
  have unpaid_cap (v : Fin 3) := other_cap _ i j v ep
  simp only [sum3] at ht ⊢
  simp only [slots,child_edges L c hz i hi] at ha ⊢
  exact balance _ _ _ _ _ _ _ _ _ _ _ ho hw (eb 0) (eb 1) (eb 2)
    (deg_sum _ _ ep) (live_bit L _ _) (live_bit L _ _) (live_bit L _ _)
    (ha 0) (ha 1) (ha 2) ht (hp 0) (hp 1) (hp 2)
    (unpaid_cap 0) (unpaid_cap 1) (unpaid_cap 2) (transverse h c i j hne hi hz)

end Ternary.Drake
