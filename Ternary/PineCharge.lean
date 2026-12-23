import Ternary.PinePool

/-! Give each live light end four units plus a triangle bonus; pay five at heavier ends. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

def tariff (L : List (Box d)) (c : Window d) :=
  if (units L c).length = 2 then 4*(goodN L c + count L c) else 5*count L c

private def fee (n g a : Nat) := if n = 2 then 8*(g+a) else 5*a*n
private def remit (L : List (Box d)) (i : Fin d) (c : Window d) :=
  fee (units L c).length (good L c i) (live L c i)
private def due (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => remit L i (child c i v)) else 0

private theorem pay3 (e n m k : Nat) (he : e % 2 = 1)
    (hn : 2 ≤ n ∧ n < e) (hm : 2 ≤ m ∧ m < e) (hk : 2 ≤ k ∧ k < e)
    (hs : n+m+k=2*e) :
    48 ≤ fee n (if e=3 then 1 else 0) 1 +
      fee m (if e=3 then 1 else 0) 1 + fee k (if e=3 then 1 else 0) 1 := by
  unfold fee
  by_cases h : e = 3 <;> simp only [h,ite_true,ite_false] <;>
    (repeat' split) <;> omega

private theorem collect (h : Double L) (c : Window d) :
    48 ≤ 24*(units L c).length + sumI (fun i => due L i c) := by
  by_cases hz : units L c = []
  · obtain ⟨i, hi, ho⟩ := odd_dir h c hz
    have ed := edge_pair L c i
    have hd := degree_bounds _ _ ed (even_degrees h c hz i hi) ho
    have ht : 48 ≤ due L i c := by
      simp only [due,hi,ite_true,remit,child_good L c i hi,live_child L c i hi,
        child_edges L c hz i hi,hz,List.length_nil,ho,sum3]
      exact pay3 _ _ _ _ ho (hd 0) (hd 1) (hd 2) (deg_sum _ _ ed)
    have := sumI_ge (fun i => due L i c) i
    omega
  · have he := even_units h c
    have := List.length_pos_iff.mpr hz
    omega

private theorem recoup (L : List (Box d)) (c : Window d) :
    sumI (fun i => remit L i c) = tariff L c*(units L c).length := by
  by_cases he : (units L c).length = 2
  · simp only [remit,fee,he,ite_true,sumI_mul,sumI_add,tariff,count,goodN]
    grind
  simp only [remit,fee,he,ite_false,sumI_end,sumI_mul,tariff,count]

theorem charge (P Q : Nat) (h : Double L) :
    48*Q*(P+3*Q)^d ≤ 24*Q*census P Q (fun c => (units L c).length) +
      P*census P Q (fun c => tariff L c*(units L c).length) := by
  have hj (i : Fin d) : Q*census P Q (due L i) ≤ P*census P Q (remit L i) := by
    unfold due
    rw [transport]
    apply Nat.mul_le_mul_left
    apply census_mono
    intro c
    split <;> omega
  have hh := sumI_mono hj
  rw [sumI_mul, sumI_mul, ← census_sumI P Q (due L),
    ← census_sumI P Q (remit L)] at hh
  have hu := census_mono P Q (collect h)
  rw [census_const, census_add, census_mul] at hu
  have hm := Nat.mul_le_mul_left Q hu
  simp only [recoup] at hh
  grind

end Ternary.Chart.Pine
