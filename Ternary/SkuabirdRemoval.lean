import Ternary.SkuabirdCopies

/-! A repeated box in a list of multiplicity at most two contributes exactly one edge. -/
namespace Ternary.Skuabird
open Lower Chart
set_option maxHeartbeats 4440000
set_option maxRecDepth 4446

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
def AtMost (L : List (Box d)) := ∀ p : Point d, tally L p≤2

theorem isolated (h : AtMost (b::b::L)) (u : a∈L) : ¬live b a := by
  rintro ⟨p,t⟩
  have v : total (b::b::L) (fun c => hit c p)≤2 := h p
  have g : hit b p≠0 ∧ hit a p≠0 := by
    unfold inter at t
    exact ⟨fun z => t (by rw [z,Nat.zero_mul]),fun z => t (by rw [z,Nat.mul_zero])⟩
  have q := member (fun c => hit c p) u
  rw [total_cons,total_cons] at v
  omega

theorem remove (h : AtMost (b::b::L)) :
    CometInd.edges (b::b::L)=CometInd.edges L+1 ∧ AtMost L := by
  have t (c) (w : c∈L) : adj b c=0 := by simp [adj,isolated h w]
  constructor
  · have z : adj b b=1 := by simp [adj,clique (b:=b) rfl]
    rw [CometInd.edges,CometInd.edges,duos,total_cons,z,duos,Sittella.sum_eq t,
      total_const,Nat.zero_mul]
    omega
  intro p
  have v : total (b::b::L) (fun c => hit c p)≤2 := h p
  rw [total_cons,total_cons] at v
  change total L (fun c => hit c p)≤2
  omega

theorem edge_sum (h : AtMost (copies A M)) :
    CometInd.edges (copies A M)=CometInd.edges A+M.length := by
  induction M with
  | nil => simp [copies]
  | cons b M j =>
    rw [copies] at h ⊢
    rw [(remove h).1,j (remove h).2,List.length_cons,Nat.add_assoc]

end Ternary.Skuabird
