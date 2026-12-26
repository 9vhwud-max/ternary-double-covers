import Ternary.VeeryBalance

/-! Paying direction prices from the shared column ledger. -/
namespace Ternary.Veery
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

def credit (r : Point d) (b : Box d) (i : Nat) (e : Item d) :=
  units e * piece (single i) r b e.1

theorem separate (w : Nat → Nat) (r : Point d) (b : Box d) (e : Item d) :
    total (axes r b) (fun i => w i * credit r b i e) =
      if slot r e.1 ∈ axes r b then
        w (slot r e.1) * (units e * edge r b e.1) else 0 := by
  let m := w (slot r e.1) * (units e * edge r b e.1)
  have eq (i : Nat) :
      w i * credit r b i e = (if i = slot r e.1 then m else 0) := by
    by_cases k : i = slot r e.1
    · subst i; simp [credit,piece,single,m]
    · simp [credit,piece,single,k,Ne.symm k]
  simp only [eq,isolate (axes_once _ _),m]

def Rates (L : List (Item d)) (r : Point d) (b : Box d) (w : Nat → Nat) :=
  ∀ e ∈ L, edge r b e.1 ≠ 0 → w (slot r e.1) * units e ≤ 2^(d-bridges r e.1)

theorem donor_cap {w : Nat → Nat} (h : Rates L r b w) (he : e ∈ L) :
    total (axes r b) (fun i => w i * credit r b i e) ≤ share r b e := by
  rw [separate, share]
  split
  · by_cases k : edge r b e.1 = 0
    · simp [k]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (h e he k)
  · exact Nat.zero_le _

theorem cash {w : Nat → Nat} (h : Rates L r b w) :
    payout L r b w ≤ total L (share r b) := by
  have p (i : Nat) : w i * flow L r b i = total L (fun e => w i * credit r b i e) := by
    rw [total_scale]; rfl
  simp only [payout,p]
  rw [interchange]
  exact total_le _ _ _ (fun _ he => donor_cap h he)

end Ternary.Veery
