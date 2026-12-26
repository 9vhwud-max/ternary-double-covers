import Ternary.PloverTicket

/-! Combine vertical receipts and the weighted noise estimate. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

theorem census_list {α : Type} (P Q : Nat) (l : List α) (f : Window d → α → Nat) :
    census P Q (fun c => total l (f c)) = total l (fun i => census P Q (fun c => f c i)) := by
  induction l with
  | nil => simp [census_const]
  | cons i l ih => simp only [total_cons,census_add,ih]

noncomputable def orders (L : List (Box d)) (I : List (Fin d)) (v : Window d) :=
  total I (ask L v)

noncomputable def fails (L : List (Box d)) (I : List (Fin d)) (v : Window d) :=
  total I (unpaid L I v)

theorem invoice (h : Double L) (P Q : Nat) (I : List (Fin d)) :
    6*Q*census P Q (orders L I) ≤
    P*census P Q (meter L I) + 6*Q*census P Q (fails L I) := by
  have ht := total_le I _ _ (fun _ hi => collect h hi P Q)
  rw [total_plus,total_scale,total_scale,total_scale] at ht
  unfold orders fails
  rw [←funext (inc_total L I),census_list,census_list,census_list]
  exact ht

def requestPrice (a Q : Nat) := 12*(2*a+1)*Q
def rankPrice (a P : Nat) := 2*(a+1)*P
def fixedPrice (a P : Nat) := 3*scale a*P

/-- This comparison is for one set of axes, before sampling. -/
theorem block (h : Double L) (P Q : Nat) {a : Nat} (ha : 1≤a) (hi : I.Nodup) :
    requestPrice a Q * census P Q (orders L I) ≤
      rankPrice a P * census P Q (priceAt L I) +
        fixedPrice a P * census P Q (countAt L) +
        requestPrice a Q * census P Q (fails L I) := by
  have := Nat.mul_le_mul_left (2*(2*a+1)) (invoice h P Q I)
  have := Nat.mul_le_mul_left P (reunited h P Q ha hi)
  unfold requestPrice rankPrice fixedPrice
  grind

end Ternary.Plover
