import Ternary.WoodcreeperEntropy

/-! The entropy penalty and endpoint imbalance ignore repeated isolated edges. -/
namespace Ternary.Woodcreeper
open Lower Chart
set_option maxHeartbeats 4460000
set_option maxRecDepth 4466

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Skuabird
theorem vanish (h : AtMost (copies A M)) {f : Box d → Box d → Nat}
    (i : ∀ a b, uneven a b=0 → f a b=0) :
    duos (copies A M) f=duos A f := by
  induction M with
  | nil => rfl
  | cons b M j =>
    rw [copies] at h ⊢
    have z (c) (w : c∈copies A M) : f b c=0 :=
      i b c (Classical.byContradiction fun t => Skuabird.isolated h w (real_mixed t).1)
    have q : f b b=0 :=
      i b b (Classical.byContradiction fun t =>
        Heronbill.one_type rfl (real_mixed t).2)
    rw [duos,total_cons,q,duos,Sittella.sum_eq z,total_const,Nat.zero_mul,
      j (Skuabird.remove h).2]
    omega

theorem charges (h : DawnMix.Mixed A M) :
    12*4^d ≤ 2^d*(8*A.length+CometInd.edges A+12*M.length)+2*duos A penalty := by
  have f : AtMost (copies A M) := fun p => Nat.le_of_eq (cover h p)
  have t := Woodcreeper.mixed h
  rwa [vanish f (f:=penalty) (fun a b z => by simp [penalty,z])] at t

theorem imbalance (h : DawnMix.Mixed A M) :
    duos A uneven=DawnCut.excess (copies A M)+2*DawnCut.pairsSaved (copies A M) := by
  have f : AtMost (copies A M) := fun p => Nat.le_of_eq (cover h p)
  have t := unevenTotal (cover h)
  rwa [vanish f (f:=uneven) (fun _ _ z => z)] at t

end Ternary.Woodcreeper
