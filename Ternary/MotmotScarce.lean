import Ternary.MotmotExtract

/-! At the cap of six, scarce columns and separate sources spend the same budget. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def scarce (z : Nat) := 3-((z-2)*(z/3))
def sixPay (z : Nat) := if z=6 then 1 else 0

noncomputable def bonusAt (A : List (Box d)) (R : List (Fin d)) (i : Fin d) :=
  if Separate A (fun x => x∈R) i then 1 else 0

theorem six_line (z : Nat) (h : z≤6) :
    (z-2)*(z/3)+scarce z=3+5*sixPay z := by
  have g : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 := by omega
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem scale_list {α : Type} (a : Nat) (T : List α) (f : α → Nat) :
    total T (fun i => a*f i)=a*total T f := by
  induction T with
  | nil => change 0=a*0;simp
  | cons b U ih => rw [total_cons,total_cons,ih,Nat.mul_add]

theorem scarcity {R : List (Fin d)} {E : Fin d → Fin d → Prop}
    (h : Account A R E) (s : ∀ i∈R, singlesAt A i≤6) :
    total R (fun i => scarce (singlesAt A i)) + total R (bonusAt A R) ≤
      5*total R (fun i => sixPay (singlesAt A i)) := by
  have hi : total R (fun _ => 3) + total R (bonusAt A R) ≤ total R (due A R) := by
    rw [←total_plus]
    apply total_le
    intro i m
    have := s i m
    unfold bonusAt due
    repeat' first | omega | split
  have lo : total R (capacity A) + total R (fun i => scarce (singlesAt A i)) ≤
      total R (fun _ => 3) + 5*total R (fun i => sixPay (singlesAt A i)) := by
    rw [←total_plus,←scale_list,←total_plus]
    apply total_le
    intro i m
    exact Nat.le_of_eq (six_line _ (s i m))
  have := h.balance
  omega

end Ternary.Motmot
