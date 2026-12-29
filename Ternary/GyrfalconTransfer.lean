import Ternary.GyrfalconPacket

/-! Sum the sparse signed estimate over physical edges. -/
namespace Ternary.Gyrfalcon
open Lower Chart
set_option maxHeartbeats 3940000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem edge (h : CometCore.Twice L) (u : a∈L) (v : b∈L) :
    census 1 1 (ind (Target L a b)) ≤ census 1 1 (ind (Charge L a b)) := by
  apply sparse_cost (plan a b) (fun _ z => disjoint z)
  rintro x ⟨m,n⟩
  obtain ⟨p,z⟩ := link h n u v m
  refine ⟨Apex L a b p,z,?_,coherent_at h u v p⟩
  obtain ⟨_,_,g,i,j,k,f,_⟩ := z
  exact pin_link f (apart h u v g i j k) (fun _ t => reached h u v t)

noncomputable def cost (L : List (Box d)) (x : Window d) : Nat :=
  duos L (fun a b => ind (Charge L a b) x)

theorem transfer (h : CometCore.Twice L) :
    3*census 1 1 (ind (Thin L)) ≤ census 1 1 (cost L) := by
  let F (x : Window d) := duos L (fun a b => ind (Target L a b) x)
  have f (x : Window d) : 3*ind (Thin L) x≤F x := by
    by_cases v : Thin L x
    · have r (a b : Box d) : ind (Target L a b) x=lit x a b := by
        rw [← show ind (Mark a b) x=lit x a b from congrFun (ind_mark ..) x]
        simp [ind,Target,v]
      simp only [F,r]
      simp [ind,v,v.2]
    simp [ind,v]
  have t := census_mono 1 1 f
  unfold F at t
  rw [census_mul,allPairs (fun x a b => ind (Target L a b) x)] at t
  unfold cost
  rw [allPairs (fun x a b => ind (Charge L a b) x)]
  exact Nat.le_trans t (duo_le (fun _ u _ v => edge h u v))

end Ternary.Gyrfalcon
