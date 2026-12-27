import Ternary.LyrebirdJoint

/-! Adjoin a fresh pair direction by replacing one occurrence. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def pad (v : Fin 3) (b : Box d) : Box (d+1) := (.omitOne v,b)

def grow (b : Box d) (A : List (Box d)) : List (Box (d+1)) :=
  pad 1 b :: pad 2 b :: A.map (pad 0)

def place (v : Fin 3) (x : Point d) : Point (d+1) := (v,x)

theorem tally_map (A : List (Box d)) (x : Point d) (v : Fin 3) :
    tally (A.map (pad 0)) (place v x)=(Side.omitOne 0).hit v * tally A x := by
  induction A with
  | nil => change 0=_*0;simp
  | cons b A ih =>
    simp only [List.map_cons,Goldcrest.tally_head,ih,Nat.mul_add]
    rfl

theorem grow_even {b : Box d} (p : FlareCut.Balanced (b::A)) :
    FlareCut.Balanced (grow b A) := by
  rintro ⟨v,x⟩
  have h := p x
  rw [Goldcrest.tally_head] at h
  change tally (grow b A) (place v x)%2=0
  rw [grow,Goldcrest.tally_head,Goldcrest.tally_head,tally_map]
  change ((Side.omitOne 1).hit v * hit b x + ((Side.omitOne 2).hit v * hit b x +
    (Side.omitOne 0).hit v * tally A x))%2=0
  have t : v=0 ∨ v=1 ∨ v=2 := (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) v
  rcases t with rfl|rfl|rfl <;> simp [Side.hit] <;> omega

end Ternary.Lyrebird
