import Ternary.NunbirdMasks

/-! Eliminate high bits with short lists or at most one pair slot. -/
namespace Ternary.Nunbird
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
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

theorem any_masks (h : fits A s) :
    ∃ M : List (Box d), M.length=2^width s ∧ ∀ w, bit A w≤total M (mark w) := by
  obtain ⟨M,n,p⟩ := cover_support h
  refine ⟨M,n,fun w => ?_⟩
  by_cases k : ∃ b∈A, vol w b≠0
  · obtain ⟨b,m,y⟩ := k
    have := p b m w y
    unfold bit;omega
  have t : total A (vol w)=0 := by
    have u : A.map (vol w)=A.map (fun _ => 0) :=
      List.map_congr_left (fun b m => Classical.byContradiction (fun y => k ⟨b,m,y⟩))
    change (A.map (vol w)).sum=0
    rw [u]
    exact (total_const A 0).trans (Nat.zero_mul _)
  unfold bit;rw [t];exact Nat.zero_le _

theorem clone {b c : Box d} (p : Twice [b,c]) (w) :
    bit [b,c] w=mark w b := by
  have r : hit b=hit c := by
    funext x
    have v := p x
    change hit b x+(hit c x+0)=0 ∨ hit b x+(hit c x+0)=2 at v
    have := hitBit b x;have := hitBit c x;omega
  have a : vol w c=vol w b := by rw [←mass_hit,←mass_hit,r]
  change (vol w b+(vol w c+0))/2%2=vol w b%2
  omega

theorem small_masks (h : Panel A) (p : Twice A)
    (g : A.length<3 ∨ width (shape A)<2) :
    ∃ M : List (Box d), M.length≤save (bit A) ∧ ∀ w, bit A w≤total M (mark w) := by
  have t := exact_save h p
  by_cases k : 3≤A.length
  · have u : width (shape A)≤1 := by omega
    obtain ⟨M,n,q⟩ := any_masks (fitting h)
    have y : Greylag.live A≤1 := by unfold Greylag.live;split <;> decide
    refine ⟨M,?_,q⟩
    have : 2^width (shape A)≤2 := Nat.pow_le_pow_right (by decide) u
    omega
  cases A with
  | nil => exact ⟨[],Nat.zero_le _,fun w => by simp [bit,total]⟩
  | cons b V =>
    have y : (b::V).length≠1 := Mint.noUnit (Shearwater.partial_even p)
    have z : V.length=1 := by simp only [List.length_cons] at k y;omega
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp z
    have u : 1+save (bit [b,c])=2 := t
    refine ⟨[b],by simp;omega,fun w => ?_⟩
    rw [clone p];exact Nat.le_refl _

end Ternary.Nunbird
