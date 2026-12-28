import Ternary.BluethroatExtract

/-! The all-pair corrected price, also for arbitrary short components. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

def tax (n : Nat) := if n=0 then 0 else 36+Tilia.fee (n-2)

/-- Only partial doubles that are neither panels nor small
are outside the scope of this cost. -/
def Admissible (A : List (Box d)) := Panel A ∨ A.length≤13

theorem charge_panel (h : Panel A) (p : Twice A) (n : 0<A.length) :
    28*CometCore.weight A+tax A.length*2^d≤32*A.length*2^d := by
  obtain ⟨j,_,G,a,f,e,t⟩ := extract p h
  have u := (Tilia.corrected a f (by omega)).1
  rw [e] at u
  rw [tax,ite_eq_right (by omega)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  have z := Nat.mul_le_mul_left (2^d) u
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 28] at z
  rw [Nat.mul_add,Nat.mul_left_comm (2^j) 28,t]
  rw [Nat.mul_left_comm (2^j) (36+_),Nat.mul_left_comm (2^j) (32*_),
      Nat.mul_comm (2^j) (2^d)]
  rw [Nat.mul_left_comm (2^d) (36+_),Nat.mul_left_comm (2^d) (32*_)] at z
  exact z

theorem charge_small (p : Twice A) (l : A.length≤13) :
    28*CometCore.weight A+tax A.length*2^d≤32*A.length*2^d := by
  have t := Woodcock.all_prices d A p l
  by_cases a : 2≤A.length
  · have e : 28*Woodcock.peak A.length+16*tax A.length=16*32*A.length := by
      rw [tax,ite_eq_right (by omega)]
      exact Woodcock.prices ⟨A.length,by omega⟩ a
    have c := congrArg (fun u => u*2^d) e
    rw [Nat.add_mul,Nat.mul_assoc 28,Nat.mul_assoc 16,
      show 16*32*A.length=16*(32*A.length) by rw [Nat.mul_assoc],Nat.mul_assoc 16 (32*_)] at c
    rw [Nat.mul_comm (2^d)] at t
    omega
  have y : A.length=0 := by
    have := Mint.noUnit (Shearwater.partial_even p)
    omega
  rw [y,show tax 0=0 by decide]
  rw [y,show Woodcock.peak 0=0 by decide,Nat.mul_zero] at t
  simp only [Nat.mul_zero,Nat.zero_mul];omega

theorem charge (h : Admissible A) (p : Twice A) :
    28*CometCore.weight A+tax A.length*2^d≤32*A.length*2^d := by
  by_cases a : A.length≤13
  · exact charge_small p a
  exact charge_panel (Or.resolve_right h a) p (by omega)

end Ternary.Bluethroat
