import Ternary.ZosteropsPurchase

/-! Adding the spending terms across all parallel section families. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

open Skua


/-- The price equals the old one at a quiet grid, but also remembers
which heavy points are used in live directions. -/
def Covered (L : List (Box d)) (J : List (Fin d)) (c : Window d) :=
  182*room J (useAt L J) c + refund J.length*room J (spent L J) c ≤
    J.length*(81*room J (countAt L) c + reserve J.length*room J (storm L) c +
      extra J.length * quiet (room J (storm L) c))

theorem sections (hj : J.Nodup) {i : Fin d} (hi : i ∈ J) {n : Nat}
    (hl : (J.erase i).length=n)
    (hp : ∀ z, Covered L (J.erase i) (child c i z)) :
    182*room J (useAt L (J.erase i)) c + refund n*room J (spent L (J.erase i)) c ≤
    n*(81*room J (countAt L) c + reserve n*room J (storm L) c +
      extra n*tickets L J c i) := by
  rw [←section_sum hj hi (useAt L (J.erase i)),←section_sum hj hi (spent L (J.erase i)),
      ←section_sum hj hi (countAt L),←section_sum hj hi (storm L)]
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  simp only [Covered,hl,tickets,openCount,mass,sum3,Nat.mul_add] at h0 h1 h2 ⊢
  omega

theorem all_cuts (hj : J.Nodup) {n : Nat} (he : J.length=n+1) (hn : 0<n)
    (hp : ∀ i ∈ J, ∀ z, Covered L (J.erase i) (child c i z)) :
    182*room J (useAt L J) c + refund n*room J (spent L J) c ≤
    J.length*(81*room J (countAt L) c + reserve n*room J (storm L) c) +
      extra n*total J (tickets L J c) := by
  let base := 81*room J (countAt L) c + reserve n*room J (storm L) c
  have ha (i : Fin d) (hi : i ∈ J) :
      182*room J (useAt L J) c + refund n*room J (spent L J) c ≤
        182*room J (fun v => 2*live L v i) c + refund n*room J (spot L i) c +
        n*base + (n*extra n)*tickets L J c i := by
    have hl : (J.erase i).length=n := by rw [List.length_erase_of_mem hi,he]; omega
    have ht := sections hj hi hl (hp i hi)
    rw [restore hi,spent_restore hi]
    change _ ≤ n*(base+_) at ht
    simp only [Nat.mul_add,←Nat.mul_assoc] at ht ⊢
    omega
  have hx := total_le J _ _ ha
  rw [total_const,total_plus,total_plus,total_plus,total_scale,total_scale,
      ←render,←spent_render,total_const,total_scale] at hx
  change _ ≤ J.length*base + _
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [he] at hx ⊢
  grind

end Ternary.Zosterops
