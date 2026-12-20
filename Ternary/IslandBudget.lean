import Ternary.Island
import Ternary.Bridge

/-! Count the strained cluster lines required in one deficient island.
No conservation between disconnected islands is needed. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

def subtotal (K f : Window d → Nat) := census 1 1 (fun c => K c * f c)

private theorem plus (f g : Window d → Nat) :
    subtotal K (fun c => f c + g c) = subtotal K f + subtotal K g := by
  simp only [subtotal,Nat.mul_add,census_add]

private theorem times (a : Nat) (f : Window d → Nat) :
    subtotal K (fun c => a*f c) = a * subtotal K f := by
  simp only [subtotal,Nat.mul_left_comm _ a,census_mul]

private theorem sumDirs (f : Fin d → Window d → Nat) :
    subtotal K (fun c => sumI (fun i => f i c)) = sumI (fun i => subtotal K (f i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i c => K c * f i c)

theorem along_closed (cl : ClosedOn L K) (i : Fin d) (f g : Window d → Nat)
    (off : ∀ c, ¬ serves L i c → f c = 0)
    (row : ∀ c, allAt i f c ≤ allAt i g c) : subtotal K f ≤ subtotal K g := by
  have localRow (c : Window d) : allAt i (fun v => K v * f v) c ≤
      allAt i (fun v => K v * g v) c := by
    by_cases hi : serves L i c
    · simpa only [allAt,sum4,sum3,cl _ _ hi,Nat.mul_add] using Nat.mul_le_mul_left (K c) (row c)
    have e (u : Cut) : f (put c i u) = 0 := off _ fun p => hi (by
      simpa only [put_twice,put_back] using keep p (axis c i))
    simp [allAt,sum4,sum3,e]
  have := census_mono 1 1 localRow
  rw [average,average] at this
  unfold subtotal; omega

noncomputable def bridgeIn (L : List (Box d)) (K : Window d → Nat) :=
  subtotal K (fun c => sumI (fun i => bridgeFlag L i c))

theorem island_bridge (h : Double L) (w : Five L) (cl : ClosedOn L K) :
    6*census 1 1 K + 2*subtotal K (single L) ≤
      6*subtotal K (count L) + bridgeIn L K := by
  have e (i : Fin d) : subtotal K (bill L i) ≤ subtotal K (receipts L i) := by
    apply along_closed cl i _ _ _ (bridge_line h w i)
    intro c hi
    simp [bill,pay,vote,hi]
  have s := sumI_mono e
  rw [←sumDirs (bill L),←sumDirs (receipts L)] at s
  have r := census_mono 1 1 (fun c => Nat.mul_le_mul_left (K c) (bonus_reserve h c))
  change subtotal K (fun c => (3+single L c)*reserve L c) ≤
      subtotal K (fun c => 3*(count L c*reserve L c)) at r
  have t := Nat.add_le_add r s
  rw [←plus,←plus] at t
  have out : (fun c => (3+single L c)*reserve L c + sumI (fun i => bill L i c)) =
      fun c => 60*(3+single L c) + 5*(hot L c * crowd L c) := by
    funext c
    unfold bill
    rw [sumI_add,sumI_mul,sumI_mul,sumI_mul,←Nat.add_assoc,←Nat.mul_add,pooled w,
      Nat.mul_comm _ 60]
    rfl
  have incoming : (fun c => 3*(count L c * reserve L c) + sumI (fun i => receipts L i c)) =
      fun c => 3*(60*count L c) + 5*(hot L c * crowd L c) +
        30*sumI (fun i => bridgeFlag L i c) := by
    funext c
    unfold receipts
    rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_mul,sumI_mul,
      ←Nat.add_assoc,←Nat.add_assoc,←Nat.mul_add,←Nat.mul_add,pooled w,
      Nat.mul_comm _ 60,Nat.mul_comm (hot L c)]
    rfl
  rw [out,incoming,plus,times,plus,plus,plus,times,times,times,times] at t
  have u : subtotal K (fun _ => 3) = 3*census 1 1 K := by
    unfold subtotal; simp only [Nat.mul_comm _ 3,census_mul]
  unfold bridgeIn; omega

theorem six_together (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ K a i, Island L K a i ∧ census 1 1 K ≤ 1024 ∧
      subtotal K (count L) < census 1 1 K ∧ 6 + 2*subtotal K (single L) ≤ bridgeIn L K := by
  obtain ⟨K,a,i,S,e⟩ := isolate h small
  have := island_bridge h w S.closed
  change subtotal K (count L) < census 1 1 K at e
  exact ⟨K,a,i,S,Nat.le_trans S.size (Nat.pow_le_pow_right (show 0<4 by decide) (w i)),e,by omega⟩

/-- No bound on the number of distinct components or on the ambient dimension. -/
theorem few_in_island (h : Double L) (w : Five L)
    (few : ∀ K a i, Island L K a i → bridgeIn L K ≤ 5 + 2*subtotal K (single L)) :
    2^d ≤ L.length := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨K,a,i,S,_,_,e⟩ := six_together h w small
  have := few K a i S
  omega

theorem same_block_size {i j : Fin d} (eq : rank L j = rank L i) :
    sumI (component L j) ≤ sumI (component L i) := by
  obtain ⟨ji,ij⟩ := same_component eq
  have comp {x y z : Fin d} (a : Path L x y) (b : Path L y z) : Path L x z := by
    induction b with
    | nil => exact a
    | step _ e ih => exact .step ih e
  apply sumI_mono
  intro t
  by_cases r : Path L j t ∧ Path L t j
  · simp [component,r,comp ij r.1,comp r.2 ji]
  simp [component,r]

theorem focus_five (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ K a i, Island L K a i ∧ sumI (component L i) = 5 ∧ census 1 1 K ≤ 1024 ∧
      subtotal K (count L) < census 1 1 K ∧ 6 + 2*subtotal K (single L) ≤ bridgeIn L K := by
  obtain ⟨K,a,i,S,b,n,t⟩ := six_together h w small
  refine ⟨K,a,i,S,Nat.le_antisymm (w i) ?_,b,n,t⟩
  apply Nat.le_of_not_lt
  intro lo
  have nil (v : Window d) (j : Fin d) (nz : K v ≠ 0) : bridgeFlag L j v = 0 := by
    apply ite_eq_right
    rintro ⟨r,_⟩
    have eq := (fixed_outside S.direction (S.connected _ nz)).2 _ r.1
    have := same_block_size eq
    have := competitors _ r.1
    have := r.2.2.2.1
    omega
  have zero (v) : K v * sumI (fun j => bridgeFlag L j v) = 0 := by
    by_cases eq : K v = 0
    · simp [eq]
    rw [show (fun j => bridgeFlag L j v) = fun _ => 0 from funext (fun j => nil v j eq),
      sumI_zero,Nat.mul_zero]
  have x : bridgeIn L K = 0 := by
    unfold bridgeIn subtotal; rw [funext zero,census_const, Nat.zero_mul]
  omega

end Ternary.Active.Refine
