import Ternary.SkuabirdBank

/-! Double every mask, accumulating one full rebate per mask. -/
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
def copies (A : List (Box d)) : List (Box d) → List (Box d)
  | [] => A
  | b::M => b::b::copies A M

theorem length (A M : List (Box d)) :
    (copies A M).length=A.length+2*M.length := by
  induction M with
  | nil => simp [copies]
  | cons b M j =>
    rw [copies,List.length_cons,List.length_cons,List.length_cons,j]
    omega

theorem point (A M : List (Box d)) (p : Point d) :
    tally (copies A M) p=tally A p+2*tally M p := by
  induction M with
  | nil => simp [copies,tally]
  | cons b M j =>
    simp only [copies,tally,List.map_cons,List.sum_cons] at j ⊢
    omega

theorem cover (h : DawnMix.Mixed A M) : Double (copies A M) :=
  fun p => (point A M p).trans (h p)

theorem reserve (A M : List (Box d)) :
    Bank (copies A M) M.length := by
  let M' := M
  have t (M : List (Box d)) (g : ∀ b∈M, b∈copies A M') :
      2*(2^d*M.length) ≤ duos (copies A M) (Snowbunting.saving (copies A M')) := by
    induction M with
    | nil => simp
    | cons b M j =>
      have u := Snowbunting.repeated (g b (by simp))
      have v := j (fun c m => g c (List.mem_cons_of_mem _ m))
      rw [copies,duos,total_cons,duos,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
  apply t
  clear t
  unfold M'
  intro b g
  induction M with
  | nil => contradiction
  | cons a M j =>
    rcases List.mem_cons.mp g with e|e
    · rw [e];simp [copies]
    simp [copies,j e]

end Ternary.Skuabird
