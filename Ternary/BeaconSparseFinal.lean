import Ternary.BeaconSparsePrice
import Ternary.BeaconUniform

/-! Plane-wise optimization. No component independence, trigger abundance
    or assumptions on the number of visible colours are needed. -/
namespace Ternary.BeaconSparse
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
open AuroraDense
set_option maxHeartbeats 2000000
variable {n : Nat} {j k : Fin n} {L : List (Box (n+1))} {i : Fin (n+1)}

variable (L i j k)
variable (g : Fin (n+1) → Window (n+1) → Nat)

noncomputable def bonus (y : Window n) :=
  max (41*extra L i j k y - face j k (fun x => bestTwo (reserveAt L i g x)) y)
      (82*extra L i j k y - face j k (fun x => sum3 (reserveAt L i g x)) y)

variable {L j k}

theorem on_face (h : Double L) (p : j ≠ k) (y : Window n) :
    face j k (base L i g) y + bonus j k L i g y ≤ face j k (actual L i g) y := by
  have a := face_le j k (fun x => (local_credit g h i x).1) y
  have b := face_le j k (fun x => (local_credit g h i x).2.1) y
  have c := face_le j k (fun x => (local_credit g h i x).2.2) y
  simp only [face_add,face_mul] at b c
  have := spill h p i y
  unfold bonus;omega

variable {g}

theorem global_credit (h : Double L) (p : j ≠ k) (ok : ∀ a x, g a x ≤ Prism.source L a x) :
    16*census 1 1 (base L i g) + census 1 1 (bonus j k L i g) ≤
      16*(114*(census 1 1 (dark L) + Prism.chosen g) + 41*census 1 1 (residue L)) := by
  have b := census_mono 1 1 (on_face i g h p)
  rw [census_add,face_census,face_census] at b
  have e : census 1 1 (actual L i g) = census 1 1 (gross L g) :=
    extend_sum (gross L g) i
  rw [e] at b
  have t : gross L g = (fun x => 114*max (dark L x) (Prism.seen g x) + 41*residue L x) := by
    funext x;unfold gross price residue surplusMark dark;rw [Nat.sub_sub]
  rw [t,census_add,census_mul,census_mul] at b
  have := Prism.unionWith h ok (dark L) (fun _ => Nat.le_refl _)
  omega

open Aurora

theorem settle (h : Double L) (w : Five L) (p : j ≠ k)
    (ok : ∀ a x, g a x ≤ Prism.source L a x)
    (paid : 1152*4^(n+1) + 21888*Prism.chosen g ≤
      192*census 1 1 (base L i g) + 12*census 1 1 (bonus j k L i g) +
      2304*census 1 1 (Junction.large L) + 80*carryOver L) :
    2^(n+1) < L.length := by
  have := Beacon.positiveLedger h w
  have := compulsory h
  have := global_credit i h p ok
  unfold carryOver at paid
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+1))
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.BeaconSparse
