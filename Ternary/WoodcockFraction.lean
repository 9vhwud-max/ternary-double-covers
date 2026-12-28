import Ternary.WoodcockCosts

/-! An explicit component bound even beyond the plain parity budget. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open Flycatcher Greylag

theorem balance {V : List (List (Box d))}
    (h : Mixed V.flatten M) (g : Solid V) (s : ∀ C∈V, C.length≤13) :
    16*2^d+credit V≤16*(V.flatten.length+M.length)+4*count13 V := by
  have := weighted h g s
  have := costs s
  omega

theorem indivisible (d n : Nat) : 2^d≠53*n := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [Nat.pow_succ]
    have := ih (n/2)
    omega

theorem fraction (h : Mixed A M) (s : ∀ C, Island A C → C.length≤13) :
    52*2^d<53*(A.length+M.length) := by
  obtain ⟨V,p,g,e⟩ := islands (mixed_even h)
  have q : Mixed V.flatten M := by
    intro y;rw [←perm_hit p];exact h y
  have k := p.length_eq
  have r (C) (m : C∈V) : C.length≤13 := s C (e C m)
  have a := balance q g r
  have := (costs r).2
  have u : 52*2^d≤53*(A.length+M.length) := by omega
  have v := indivisible d (2^d-(A.length+M.length))
  omega

end Ternary.Woodcock
