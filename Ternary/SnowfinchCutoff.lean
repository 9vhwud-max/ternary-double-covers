import Ternary.SnowfinchWeighted

/-! Count only pairs of actual neighbors that are far apart. -/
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
noncomputable def far (k : Nat) (L : List (Box d)) :=
  total L (fun b => duos (L.erase b) (badPair k b))

theorem center (h : Double L) (w : L.Perm (b::A)) (k : Nat) :
    2^(k+2)*cross k b A ≤ 2^d*duos A (badPair k b) := by
  rw [Smew.cross,←Mangotree.scale,←Mangotree.scale]
  exact Pinkfoot.duo_le (fun _ u _ v => Beardedreedling.quote h w u v k)

theorem cut (h : Double L) (k : Nat) :
    2^(k+2)*pairLoad k L ≤ 2^d*far k L := by
  rw [pairLoad,far,←total_scale,←total_scale]
  exact total_le L _ _ (fun b m => center h (List.perm_cons_erase m) k)

theorem scaled (h : Double L) (k : Nat) :
    2^(k+1)*((12+18*k)*2^d) ≤
      2^(k+1)*((8+8*k)*L.length+(1+4*k)*CometInd.edges L)+far k L := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  have s := Nat.mul_le_mul_left (2^(k+1)) (Snowfinch.weighted h k)
  have t := cut h k
  rw [Nat.pow_succ _ (k+1)] at t
  rw [Nat.mul_left_comm (2^d),Nat.mul_left_comm (2^d),←Nat.mul_pow,show 2*2=4 by decide]
  grind

end Ternary.Snowfinch
