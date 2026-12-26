import Ternary.KittiwakePure

/-! Several rectangular sets of tests, at a price of one per ticket. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


abbrev Ticket (d : Nat) := Fin d → Cut → Prop

noncomputable def width (p : Cut → Prop) := Greylag.four (fun u => if p u then 1 else 0)

theorem width_le {p q : Cut → Prop} (h : ∀ u, p u → q u) : width p ≤ width q := by
  apply Greylag.four_mono
  intro u
  split
  · next e => rw [ite_eq_left (h _ e)];exact Nat.le_refl 1
  exact Nat.zero_le _

def passes (P : Ticket d) (x : Window d) := ∀ j, P j (axis x j)

def Financed (A M : List (Box d)) (C : List (Ticket d)) :=
  ∀ x, Paid A M x ∨ ∃ P∈C, passes P x

def dropAt (i : Fin (d+1)) (P : Ticket (d+1)) : Ticket d := fun j => P (old i j)

noncomputable def route (C : List (Ticket (d+1))) (i : Fin (d+1)) (u : Cut) :=
  (C.filter (fun P => decide (P i u))).map (dropAt i)

theorem on_route {C : List (Ticket (d+1))} {i : Fin (d+1)} {u : Cut} {Q : Ticket d} :
    Q∈route C i u ↔ ∃ P∈C, P i u ∧ dropAt i P=Q := by
  simp [route,and_assoc]

theorem here (x : Window d) (i : Fin (d+1)) (u : Cut) :
    axis (extendAt x i u) i = u := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ k => exact ih x.2 k

theorem relay {C : List (Ticket (d+1))} {i : Fin (d+1)} {u : Cut} {x : Window d}
    (h : ∃ P∈C, passes P (extendAt x i u)) :
    ∃ Q∈route C i u, passes Q x := by
  obtain ⟨P,m,b⟩ := h
  refine ⟨dropAt i P,on_route.mpr ⟨P,m,by simpa only [here] using b i,rfl⟩,?_⟩
  intro j
  simpa only [old_window,dropAt] using b (old i j)

theorem route_total (C : List (Ticket (d+1))) (i : Fin (d+1)) :
    Greylag.four (fun u => (route C i u).length) = total C (fun P => width (P i)) := by
  induction C with
  | nil => rfl
  | cons P C ih =>
    have q (u) : (route (P::C) i u).length =
        (if P i u then 1 else 0) + (route C i u).length := by
      by_cases h : P i u <;> simp [route,h,Nat.add_comm]
    simp only [q,four_add,ih,total_cons,width]

end Ternary.Kittiwake
