import Ternary.ShovelerWitness

/-! Only mixed columns need to be cut. -/
namespace Ternary.Shoveler
open Lower Chart
set_option maxHeartbeats 2630000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
def tail (b : Box (d+2)) : Box (d+1) := (b.1,b.2.2)

def skip (B : List (Box (d+2))) := B.map tail

/-- Allow r columns before the all-pair suffix. No prefix tests
are imposed while checking the earlier columns. -/
def Fits : Nat → {d : Nat} → List (Box (d+1)) → Prop
  | 0, _, A => Wide A
  | _+1, 0, _ => True
  | r+1, _+1, B => Joint B ∧ Fits r (skip B)

variable {r : Nat}

theorem fits_sub {C : List (Box (d+1))} (p : Fits r A) (s : ∀ b∈C, b∈A) :
    Fits r C := by
  induction r generalizing d with
  | zero => exact fun b hb => p b (s b hb)
  | succ r ih =>
    cases d with
    | zero => trivial
    | succ d =>
      refine ⟨joint_sub p.1 s,ih p.2 ?_⟩
      intro b hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact List.mem_map.mpr ⟨c,s c hc,rfl⟩

theorem inherit_fit (p : Fits (r+1) B) (u : Cut) : Fits r (branch u B) := by
  apply fits_sub p.2
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (Rosefinch.crop_row (turn B) u hb)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

end Ternary.Shoveler
