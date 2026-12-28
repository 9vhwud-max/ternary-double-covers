import Ternary.WoodcockGap

/-! Apply the all-pair spectrum and realize all twelve nonempty prices. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- The all-pair frontier, expressed in sixteenths. -/
theorem prices :
    ∀ n : Fin 14, 2≤n.val →
      28*peak n.val+16*(36+Tilia.fee (n.val-2))=16*32*n.val := by decide +kernel

theorem pure_price (p : Twice A) (a : Elm.Pure A) (l : A.length≤13) :
    16*CometCore.weight A≤2^d*peak A.length := by
  have e : CometCore.weight A=CometCore.bill A := by
    rw [CometCore.weight,funext (Greylag.same_bit p)]
    rfl
  rw [e]
  by_cases r : 2≤A.length
  · have m := (Tilia.corrected a p (by omega)).1
    have t := congrArg (fun v => v*2^d) (prices ⟨A.length,by omega⟩ r)
    change (28*peak A.length + 16*(36+Tilia.fee (A.length-2)))*2^d = 16*32*A.length*2^d at t
    rw [Nat.mul_comm (2^d)]
    rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_assoc 16] at t
    rw [Nat.mul_assoc 32] at m
    rw [Nat.mul_assoc] at t
    omega
  have : A=[] := List.length_eq_zero_iff.mp (by
    have := Mint.noUnit (Shearwater.partial_even p);omega)
  subst A
  have b := (Shearwater.twelve d [] p (by simp)).1
  rw [←e];simp at b;omega

theorem sharp {n : Nat} (s : 2≤n) (l : n≤13)
    (u : Tilia.need (n-2)≤d) :
    ∃ C : List (Box d), Elm.Pure C ∧ Twice C ∧ C.length=n ∧
      16*CometCore.weight C=2^d*peak n := by
  obtain ⟨C,a,p,r,t⟩ := (Tilia.frontier n d s).mpr u
  refine ⟨C,a,p,r,?_⟩
  have b := congrArg (fun v => v*2^d) (prices ⟨n,by omega⟩ s)
  change (28*peak n + 16*(36+Tilia.fee (n-2)))*2^d = 16*32*n*2^d at b
  have e : CometCore.weight C=CometCore.bill C := by
    rw [CometCore.weight,funext (Greylag.same_bit p)]
    rfl
  rw [e];grind

end Ternary.Woodcock
