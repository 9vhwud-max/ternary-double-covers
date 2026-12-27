import Ternary.NightingaleLow
import Ternary.Tilt

namespace Ternary.Oystercatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Projection
variable {d n a b : Nat} {L E R S : List (Box d)} {p : Query d}

/-! Hölder on a union of marks without any flips. -/

section
/-- Tensorize a local inequality on actual marks, with no flips
and no assumption that the boxes cover the ternary cube. -/
theorem tensor (T : Test n) (p : Query d) (s t : Box d) (v : Window d)
    (hs : signature p s = signature p t) (hv : vol v s = 1) :
    factors T.D p * Projection.weight T.W p v ^ (n+1) ≤
      core T.fine p s v ^ n * core T.rough p t v := by
  induction d with
  | zero => simp [core,Projection.weight,factors]
  | succ d ih =>
    have hh : bit p.1 s.1 = bit p.1 t.1 := congrArg Prod.fst hs
    have ht : signature p.2 s.2 = signature p.2 t.2 := congrArg Prod.snd hs
    rw [vol] at hv
    have hv : overlap v.1 s.1 = 1 ∧ vol v.2 s.2 = 1 := by
      rcases overlap_cases v.1 s.1 with h|h|h <;> rw [h] at hv <;> omega
    have hm := Nat.mul_le_mul (T.local_bound _ _ _ _ hh hv.1)
      (ih p.2 s.2 t.2 v.2 ht hv.2)
    rw [factors,Projection.weight,core,core,Nat.mul_pow,Nat.mul_pow]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hm (Nat.le_of_eq (by ac_rfl)))

def bill (F : Kernel) (p : Query d) (L : List (Box d)) (v : Window d) :=
  total L (fun s => core F p s v)

theorem bill_sum (F : Kernel) {M : Nat} (h : ∀ q s, Projection.four (F q s) = M)
    (p : Query d) (L : List (Box d)) :
    census 1 1 (bill F p L) = M^d*L.length := by
  unfold bill
  rw [census_total]
  simp only [(fun b => (kernel_size F h p b).1),total_const]

theorem local_bill (T : Test n) (hr : Represents p E S) (v : Window d)
    (hv : ∃ s ∈ E, vol v s = 1) :
    factors T.D p * Projection.weight T.W p v ^ (n+1) ≤
      bill T.fine p E v ^ n * bill T.rough p S v := by
  obtain ⟨s,hs,hv⟩ := hv
  obtain ⟨t,ht,he⟩ := hr s hs
  exact Nat.le_trans (tensor T p s t v he hv) (Nat.mul_le_mul
    (Nat.pow_le_pow_left (member_cost (fun x => core T.fine p x v) hs) n)
    (member_cost (fun x => core T.rough p x v) ht))

def Seen (U : Window d → Nat) (E : List (Box d)) :=
  ∀ v, U v = 0 ∨ U v = 1 ∧ ∃ s ∈ E, vol v s = 1

theorem weighted (T : Test n) (hn : 1≤n) (hr : Represents p E S)
    {U : Window d → Nat} (hu : Seen U E) :
    factors T.D p * census 1 1 (fun v => U v*Projection.weight T.W p v) ^ (n+1) ≤
      (T.M^d*E.length)^n * (T.M^d*S.length) := by
  rw [←bill_sum T.fine T.fine_sum p E,←bill_sum T.rough T.rough_sum p S]
  apply lift_holder hn
  intro v
  rcases hu v with hz|⟨hz,hv⟩
  · simp [hz]
  simpa only [hz,Nat.one_mul] using local_bill T hr v hv
end

end Ternary.Oystercatcher
