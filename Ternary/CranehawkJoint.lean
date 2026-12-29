import Ternary.FrostwingIn

/-! Quantitative interference bound without a magnitude penalty. -/
namespace Ternary.Cranehawk
open Lower Chart
set_option maxHeartbeats 5060000
set_option maxRecDepth 5066

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly
open Leaftosser
open Myrtlefinch
open Owletnightjar
open Shiningbird
open Frostwing

theorem combined (h : Covers L) (r : Point d) :
    maskSum d (senders L r) ≤ 2 * maskSum d (receivers L r) := by
  suffices ∀ A : List (Fan d),
      maskSum d (fun m => total A (send L r m)) ≤
        2 * maskSum d (fun m => total A (receive L r m)) from this _
  intro A
  induction A with
  | nil => simp
  | cons D A ih =>
    simp only [total_cons,mask_add,Nat.mul_add]
    exact Nat.add_le_add (paired h r D) ih

noncomputable def cost (L : List (Item d)) (r : Point d) := maskSum d (tollAt L r)

noncomputable def overlap (L : List (Item d)) (r : Point d) :=
  maskSum d (fun m => weight L r m - 1)

theorem joint (h : Covers L) (r : Point d) :
    2^d + big L r ≤ L.length + cost L r := by
  have hv := mask_mono (vertex_price h r)
  simp only [mask_add,mask_double,flat,Nat.one_mul] at hv
  have hs := combined h r
  have hm := balanced L r
  have ha := accounts L r
  unfold cost
  omega

theorem double_charge (h : Covers L) (r : Point d) :
    cost L r ≤ 2 * overlap L r := by
  unfold cost overlap
  rw [← mask_double]
  exact mask_mono (toll_cap h r)

theorem overlap_test (h : Covers L) (r : Point d) :
    2^d + big L r ≤ L.length + 2 * overlap L r := by
  have hx := joint h r
  have hy := double_charge h r
  omega

end Ternary.Cranehawk
