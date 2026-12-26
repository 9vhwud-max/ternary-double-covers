import Ternary.PloverPure

/-! The uniform directions cover the ticket cost with the distance budget. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Pine
theorem endpoint_nonzero (h : Double L) {v : Window d} {i : Fin d} (hl : live L v i=1) :
    2≤countAt L v := by
  obtain ⟨p,z,hp,hz,ho,rfl⟩ := parent hl
  rw [countAt,child_edges L p hz i hp]
  exact (degree_bounds _ _ (edge_pair L p i) (even_degrees h p hz i hp) ho z).1

theorem endpoint_distinct (h : Double L) {v : Window d} (hv : countAt L v=2) (i : Fin d) :
    live L v i ≤ prodAt (units L v) i := by
  by_cases he : live L v i = 1
  · rw [he]
    obtain ⟨p,u,hp,hz,ho,rfl⟩ := parent he
    unfold countAt at hv
    rw [child_edges L p hz i hp] at hv ⊢
    exact Nat.le_of_eq (productive_at_two _ _ (edge_pair L p i) (even_degrees h p hz i hp) ho u hv).symm
  have := live_bit L v i; omega

noncomputable def meter (L : List (Box d)) (I : List (Fin d)) (v : Window d) :=
  2*total (core L I v) (live L v)

private theorem by_size (a g r n : Nat) (hn : 4 ≤ n) (hg : g≤r) :
    (2*a+1)*(2*g) ≤ (a+1)*(r*n) := by
  have := Nat.mul_le_mul_left (a+1) (Nat.mul_le_mul hg hn)
  grind

theorem individual (h : Double L) (a : Nat) (I : List (Fin d)) (v : Window d) :
    (2*a+1)*meter L I v ≤
    (a+1)*priceAt L I v + profit a L (core L I v) v*countAt L v := by
  have hr := rank_bill L I v
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left (a+1) hr) (Nat.le_refl _))
  have he : countAt L v%2=0 := even_units h v
  by_cases hl : countAt L v=2
  · have hp : total (core L I v) (live L v) ≤ spread L (core L I v) v :=
      total_le _ _ _ (fun i _ => endpoint_distinct h hl i)
    have := Nat.mul_le_mul_left (2*a+1) hp
    have hg : ∀ x y : Nat, x≤y+(x-y) := by intros; omega
    have hh := hg ((2*a+1)*spread L (core L I v) v) ((a+1)*(core L I v).length)
    simp only [meter,profit,lit,hl,ite_true,Nat.one_mul,excess]
    grind
  by_cases hn : countAt L v=0
  · have ht (i : Fin d) : live L v i = 0 := by
      have := live_bit L v i
      by_cases hx : live L v i=1
      · have := endpoint_nonzero h hx; omega
      omega
    simp [meter,funext ht,total_const]
  have hg := total_le (core L I v) (live L v) (fun _ => 1) (fun i _ => live_bit L v i)
  rw [total_const,Nat.one_mul] at hg
  exact Nat.le_trans (by_size a _ _ _ (by omega) hg) (Nat.le_add_right _ _)

theorem tariff (h : Double L) (P Q : Nat) {a : Nat} (ha : 1 ≤ a) (hi : I.Nodup) (c : Window d) :
    (2*(2*a+1))*panel P Q I c (meter L I) ≤
      (2*(a+1))*panel P Q I c (priceAt L I) +
      3*scale a*panel P Q I c (countAt L) := by
  have hm (v : Window d) (hv : shares I c v) :
      (2*a+1)*meter L I v ≤
        (a+1)*priceAt L I v + profit a L (core L I c) v*countAt L v := by
    rw [←core_eq L hv]
    exact individual h a I v
  have hu := panel_le P Q I c hm
  rw [panel_mul,panel_plus,panel_mul] at hu
  have he := distance_budget P Q ha (all_pair L I c) (core_sub L I c) (core_nodup L hi c)
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2 (a+1)]
  omega

theorem reunited (h : Double L) (P Q : Nat) {a : Nat} (ha : 1 ≤ a) (hi : I.Nodup) :
    (2*(2*a+1))*census P Q (meter L I) ≤
      (2*(a+1))*census P Q (priceAt L I) +
      3*scale a*census P Q (countAt L) := by
  have ht := census_mono 1 1 (tariff h P Q ha hi)
  simp only [census_mul,census_add,panels P Q hi] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^I.length from Nat.pow_pos (by decide))
  grind

end Ternary.Plover
