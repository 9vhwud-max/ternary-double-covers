import Ternary.WheatearStrict

/-! At least four times the deficit plus one genuinely over-budget components. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

open Flycatcher Greylag

theorem required {V : List (List (Box d))}
    (h : Mixed V.flatten M) (g : Solid V) (x : V.flatten≠[])
    (s : ∀ C∈V, C.length≤13) :
    4*2^d+1≤4*(V.flatten.length+M.length)+total V overrun := by
  apply strict_charge h g x (by decide)
  · exact fun C o => quarter (all_twice h g o) (s C o)
  intro C o w
  rw [Nat.mul_add,Nat.mul_left_comm] at w
  exact equality_panel (all_twice h g o) (s C o) (by omega)

theorem deficit (h : Mixed A M) (x : A≠[]) (s : ∀ C, Island A C → C.length≤13)
    (r : Nat) (b : A.length+M.length+r≤2^d) :
    ∃ V, A.Perm V.flatten ∧ Solid V ∧ (∀ C∈V, Island A C) ∧
      4*r+1≤total V overrun ∧
      ∀ C∈V, overrun C=1 → C.length=13 ∧ Panel C ∧
        2^d*C.length<CometCore.weight C := by
  obtain ⟨V,p,g,e⟩ := islands (mixed_even h)
  have q : Mixed V.flatten M := by
    intro y;rw [←perm_hit p];exact h y
  have k := p.length_eq
  have y : V.flatten≠[] := List.length_pos_iff.mp (by
    rw [←k];exact List.length_pos_iff.mpr x)
  have a := required q g y (fun C m => s C (e C m))
  exact ⟨V,p,g,e,by omega,fun C m => costly (all_twice q g m) (s C (e C m))⟩

end Ternary.Wheatear
