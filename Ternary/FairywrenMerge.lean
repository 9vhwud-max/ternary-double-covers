import Ternary.FairywrenOverlap

/-! The common marks supply exactly the amount needed in a binary merge. -/
namespace Ternary.Fairywren
open Lower Chart
set_option maxHeartbeats 4300000
set_option maxRecDepth 4306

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
theorem fork (w : L.Perm (A++B)) (a : Packed b L)
    (f : FullSplit b L i) (z : i∉I)
    (s : Good (i::I) b A) (t : Good (i::I) b B) :
    Good I b L := by
  obtain ⟨r,p,u,l,h⟩ := s
  obtain ⟨m,q,v,n,j⟩ := t
  refine ⟨a,1,by decide,?_,node_mark a f z⟩
  have e := census_mono 1 1 (fun x => compensate w r m f z u v x (h x) (j x))
  rw [census_add,census_mul,census_add,census_add,bit_mass a] at e
  have d2 := Nat.mul_le_mul_left 2 e
  have g := halved w a r m
  rw [width_split w,Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  unfold billOf at *
  have xp : (1-p)*2^d+p*2^d=2^d := by rw [←Nat.add_mul,Nat.sub_add_cancel u,Nat.one_mul]
  have xq : (1-q)*2^d+q*2^d=2^d := by rw [←Nat.add_mul,Nat.sub_add_cancel v,Nat.one_mul]
  have g1 := congrArg (fun k => (p+q)*k) g
  grind

end Ternary.Fairywren
