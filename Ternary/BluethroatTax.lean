import Ternary.BluethroatCharge

/-! Sum the size correction and retain nine units per nonempty group. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

variable {V : List (List (Box d))}

def taxes (V : List (List (Box d))) := total V (fun C => tax C.length)

theorem group_cost (a : ∀ C∈V, Admissible C) (p : ∀ C∈V, Twice C) :
    28*total V CometCore.weight+taxes V*2^d≤32*V.flatten.length*2^d := by
  induction V with
  | nil => simp [total,taxes]
  | cons C V ih =>
    have u := charge (a C List.mem_cons_self) (p C List.mem_cons_self)
    have t := ih (fun _ m => a _ (List.mem_cons_of_mem C m))
      (fun _ m => p _ (List.mem_cons_of_mem C m))
    simp only [taxes,total_cons,List.flatten_cons,List.length_append,
      Nat.mul_add,Nat.add_mul] at t ⊢
    omega

theorem aggregate (h : Mixed V.flatten M) (g : Solid V)
    (a : ∀ C∈V, Admissible C) :
    28*2^d+taxes V≤32*V.flatten.length+28*M.length := by
  have q := full_count _ (all_paid h g)
  rw [mass_count] at q
  have p := group_cost a (fun _ m => all_twice h g m)
  have t := Nat.mul_le_mul_left 28 q
  rw [Nat.mul_add,←Nat.mul_assoc, Nat.mul_comm (2^d) M.length,←Nat.mul_assoc 28 M.length] at t
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  rw [Nat.add_mul,Nat.add_mul];omega

theorem tax_lower (V : List (List (Box d))) : 36*Greylag.groups V≤taxes V := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons C V ih =>
    have q : 36*Greylag.live C≤tax C.length := by
      cases C with
      | nil => exact Nat.le_refl _
      | cons b C =>
        change 36≤tax (C.length+1)
        rw [tax,ite_eq_right (by omega)]
        omega
    change 36*(Greylag.live C+Greylag.groups V)≤tax C.length+taxes V
    omega

theorem averaged (h : Mixed V.flatten M) (g : Solid V)
    (a : ∀ C∈V, Admissible C) :
    7*2^d+9*Greylag.groups V≤8*V.flatten.length+7*M.length := by
  have := aggregate h g a
  have := tax_lower V
  omega

end Ternary.Bluethroat
