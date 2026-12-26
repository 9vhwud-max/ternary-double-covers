import Ternary.MurreSever

/-! The triangle degree equations and their realization at a common port. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def size3 (f : Fin 3 → Nat) := f 0 + f 1 + f 2

def Balance (r : Fin 3 → Nat) := size3 r % 2 = 0 ∧ ∀ i, 2*r i ≤ size3 r

def hinges (q : Point d) (r : Fin 3 → Nat) (i : Fin 3) : List (Box (d+1)) :=
  List.replicate (size3 r / 2 - r i) (Side.omitOne i,site q)

def bars (q : Point d) (r : Fin 3 → Nat) :=
  hinges q r 0 ++ hinges q r 1 ++ hinges q r 2

theorem hinge_dim (q : Point d) (r : Fin 3 → Nat) (i : Fin 3) : Dims (hinges q r i) := by
  intro z m
  have g := (List.mem_replicate.mp m).2
  subst z
  exact bridge i q

theorem bar_dim (q : Point d) (r : Fin 3 → Nat) : Dims (bars q r) :=
  dim_join (dim_join (hinge_dim _ _ _) (hinge_dim _ _ _)) (hinge_dim _ _ _)

theorem repeated (a : Nat) (b : Box d) (x : Point d) :
    tally (List.replicate a b) x = a * hit b x := by
  induction a with
  | zero => simp [tally]
  | succ a ih =>
    rw [List.replicate_succ,Nat.succ_mul]
    change hit b x + tally (List.replicate a b) x = _
    rw [ih,Nat.add_comm]

theorem hinge_load (q : Point d) (r : Fin 3 → Nat) (i : Fin 3) (x : Point (d+1)) :
    tally (hinges q r i) x = (size3 r / 2 - r i) * ((Side.omitOne i).hit x.1 * pin q x.2) :=
  repeated _ _ _

theorem bar_load (q : Point d) (r : Fin 3 → Nat) (e : Balance r) (x : Point (d+1)) :
    tally (bars q r) x = r x.1 * pin q x.2 := by
  rw [bars,join_tally,join_tally,hinge_load,hinge_load,hinge_load]
  have a := e.1
  have b := e.2 0
  have c := e.2 1
  have k := e.2 2
  have i : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
  unfold size3 at *
  rcases i with i|i|i <;> rcases pin_cases q x.2 with h|h <;>
    simp [Side.hit,i,h] <;> omega

theorem balance_small (r : Fin 3 → Nat) (h : ∀ i, r i ≤ 1)
    (e : size3 r % 2 = 0) : Balance r := by
  refine ⟨e,?_⟩
  intro i
  have := h i
  have j : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  unfold size3 at *
  rcases j with rfl|rfl|rfl <;> omega

end Ternary.Murre
