import Ternary.PufflegCluster

/-! Every actual rooted obstruction contains a closed strongly connected unmarked subgraph of size at least four. -/
namespace Ternary.Puffleg
open Lower Chart
set_option maxHeartbeats 3360000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
open Crake
variable {Q : List (Box d)} {e : Nat}
open Firefinch
open Greatauk
open Crossbill
open Monkbird
variable {k l : Fin d}
variable {R : Fin d → Prop}
structure Hub (A M : List (Box d)) (R : Fin d → Prop) {n : Nat} (f : Fin n → Fin d) : Prop where
  large : 4≤n
  inj : ∀ i j, f i=f j → i=j
  inside : ∀ i, R (f i)
  active : ∀ i, Solo A (f i)
  shut : ∀ i k, Monkbird.Arrow A M (f i) k → ∃ j, f j=k
  strong : Malkoha.Links (fun i j => Monkbird.Arrow A M (f i) (f j))

theorem hub (r : Bullfinch.Stress A M) (c : Monkbird.Closed A M R)
    (y : R i) (b : Solo A i) : ∃ n, ∃ f : Fin n → Fin d, Hub A M R f := by
  obtain ⟨s,h⟩ := cluster r.even c y b
  obtain ⟨t,v,z⟩ := smallest h
  have a (l : Fin t.length) := v.mixed _ (t.get_mem l)
  have g (l : Fin t.length) (k : Fin d) (u : Monkbird.Arrow A M (t.get l) k) :
      ∃ j, t.get j=k := List.mem_iff_get.mp (v.shut _ (t.get_mem l) _ u)
  exact ⟨t.length,t.get,Puffleg.width r v.pos g a,Malkoha.indices v.diff,
    fun l => v.inside _ (t.get_mem l),a,g,linked v z⟩

theorem inside_island {n o : Nat} {L : List (Box o)} {g : Fin d → Fin o}
    {f : Fin n → Fin d} (t : Ptarmigan.Island L A M g f) :
    ∃ m, ∃ b : Fin m → Fin d, Hub A M (fun x => ∃ i, f i=x) b := by
  let j : Fin n := ⟨0,t.shut.pos⟩
  refine hub t.witness.bad ?_ ⟨j,rfl⟩ (t.mixed j)
  rintro _ ⟨i,rfl⟩ k z
  exact t.shut.closed i _ (Monkbird.ordinary z)

theorem double {L : List (Box d)} (u : Double L) (w : L.length≤2^d) :
    ∃ o, ∃ D Q : List (Box o), ∃ g, ∃ n, ∃ f : Fin n → Fin o, Ptarmigan.Island L D Q g f ∧
      ∃ m, ∃ b : Fin m → Fin o, Hub D Q (fun x => ∃ i, f i=x) b := by
  obtain ⟨o,D,Q,g,n,f,t⟩ := Ptarmigan.necessary u w
  exact ⟨o,D,Q,g,n,f,t,inside_island t⟩

end Ternary.Puffleg
