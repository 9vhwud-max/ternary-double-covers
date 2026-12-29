import Ternary.PloverlingDivide

/-! A different integer entropy slope for every box occurrence. -/
namespace Ternary.Shorelark
open Lower Chart
set_option maxHeartbeats 4520000
set_option maxRecDepth 4526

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
open Seagull
variable {f : Nat → Nat} {a0 : Nat}
/-- An integer price may be selected from a different slope at every degree. -/
def Fits (a0 : Nat) (f : Nat → Nat) :=
  ∀ r, ∃ j, a0*(2^j*(j+2)+r)≤2^j*f r

noncomputable def degree (L : List (Box d)) (b : Box d) :=
  total L (adj b)-1

theorem incident (g : L.Perm (b::A)) :
    degree L b=total A (adj b) ∧
    localEntropy b L=localEntropy b A := by
  have t : adj b b=1 := by simp [adj,clique (b:=b) rfl]
  have v : entropyAt b b=0 := by simp [entropyAt,Whipbird.loop_depth]
  constructor
  · rw [degree,total_perm g,total_cons,t];omega
  rw [localEntropy,localEntropy,total_perm g,total_cons,v,Nat.zero_add]

theorem local_slope (h : CometCore.Twice L) (u : b∈L) (j : Nat) :
    2^j*(localEntropy b L+2^d)≤2^j*j*2^d+2^d*degree L b := by
  have v := List.perm_cons_erase u
  have s := total_le (L.erase b) _ _ (fun c _ => Booby.arc j b c)
  rw [total_scale,total_plus,total_plus,total_scale,total_scale,
    Swamphen.partition h v] at s
  rw [(incident v).1,(incident v).2]
  exact s

theorem at_box (h : CometCore.Twice L) (g : Fits a0 f) (u : b∈L) :
    a0*(3*2^d+localEntropy b L) ≤ 2^d*f (degree L b) := by
  obtain ⟨j,t⟩ := g (degree L b)
  have v := Nat.mul_le_mul_left a0 (local_slope h u j)
  have w := Nat.mul_le_mul_left (2^d) t
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
  grind

end Ternary.Shorelark
