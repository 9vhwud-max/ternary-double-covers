import Ternary.SnowfinchCutoff

/-! A sufficient test using only degrees and the diameter of the split sets. -/
namespace Ternary.Snowfinch
open Lower Chart
set_option maxHeartbeats 4350000
set_option maxRecDepth 4356

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
open Seagull
open Beardedreedling
open Smew
def Diameter (k : Nat) (L : List (Box d)) :=
  ∀ (b : Box d) (A : List (Box d)), L.Perm (b::A) →
    ∀ c∈A, ∀ a∈A, live b c → live b a → Owlfinch.distance [] b c a≤k

theorem sufficient (h : Double L) (k : Nat)
    (u : 2^(k+1)*((1+4*k)*CometInd.edges L)+far k L ≤
      2^(k+1)*((4+10*k)*L.length)) : 2^d≤L.length := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<12+18*k by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k+1))
  have s := scaled h k
  grind

theorem vanishes (v : Diameter k L) : far k L=0 := by
  have t (C : List (Box d)) : duos C (fun _ _ => 0)=0 := by
    induction C with
    | nil => rfl
    | cons c C ih => simp only [duos,total_const,Nat.zero_mul,ih,Nat.zero_add]
  have z (b : Box d) (m : b∈L) : duos (L.erase b) (badPair k b)=0 := by
    have e (c) (g : c∈L.erase b) (a) (w : a∈L.erase b) : badPair k b c a=0 := by
      unfold badPair
      split
      · next j => exact False.elim (Nat.not_lt_of_le
          (v _ _ (List.perm_cons_erase m) _ g _ w j.1 j.2.1) j.2.2)
      · rfl
    rw [Sittella.pairs_eq e,t]
  rw [far,Sittella.sum_eq z,total_const,Nat.zero_mul]

theorem small (h : Double L) (v : Diameter k L)
    (u : (1+4*k)*CometInd.edges L ≤ (4+10*k)*L.length) : 2^d≤L.length := by
  apply sufficient h k
  rw [vanishes v,Nat.add_zero]
  exact Nat.mul_le_mul_left _ u

theorem two (h : Double L) (v : Diameter 2 L)
    (u : 3*CometInd.edges L ≤ 8*L.length) : 2^d≤L.length := by
  exact small h v (by omega)

end Ternary.Snowfinch
