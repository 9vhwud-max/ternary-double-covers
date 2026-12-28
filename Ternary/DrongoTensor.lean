import Ternary.DrongoFactor

/-! A seven-row representation of the constant bit and all its tensor powers. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

variable {k : Nat} {U : List (List (Box d))} {V : List (List (Box k))}

def WholeCube (U : List (List (Box d))) :=
  (∀ C∈U, Panel C) ∧ together U firstBit=(fun _ => 1)

theorem times_count (U : List (List (Box d))) (V : List (List (Box k))) :
    (times U V).length=U.length*V.length := by
  induction U with
  | nil => simp [times]
  | cons a U ih =>
    unfold times at *
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem combine (a : WholeCube U) (b : WholeCube V) : WholeCube (times U V) := by
  constructor
  · intro C m
    obtain ⟨y,t,v⟩ := List.mem_flatMap.mp m
    obtain ⟨z,r,rfl⟩ := List.mem_map.mp v
    exact panel_product (a.1 y t) (b.1 z r)
  funext w
  obtain ⟨x,y,rfl⟩ := blocks (d:=d) (k:=k) w
  rw [product_joint,a.2,b.2]
  rfl

theorem seed_complete : WholeCube seed := by
  refine ⟨?_,low_joint⟩
  intro C m
  obtain ⟨y,r,rfl⟩ := List.mem_map.mp m
  exact valid y r

theorem build (n : Nat) : ∃ U : List (List (Box (3*n))), WholeCube U ∧ U.length=7^n := by
  induction n with
  | zero =>
    refine ⟨[[()]],⟨?_,?_⟩,rfl⟩
    · exact fun _ _ j => Fin.elim0 j
    funext w;cases w;rfl
  | succ n ih =>
    obtain ⟨V,q,h⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨times seed V,combine seed_complete q,by
      rw [times_count,h,show seed.length=7 from rfl,Nat.pow_succ,Nat.mul_comm]⟩

end Ternary.Drongo
