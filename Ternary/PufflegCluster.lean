import Ternary.PufflegFour

/-! Select an internally strongly connected closed subset using only unmarked arrows. -/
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
structure Cluster (A M : List (Box d)) (R : Fin d → Prop) (s : List (Fin d)) : Prop where
  pos : 0<s.length
  diff : s.Nodup
  inside : ∀ i∈s, R i
  mixed : ∀ i∈s, Solo A i
  shut : ∀ i∈s, ∀ j, Monkbird.Arrow A M i j → j∈s

variable {s : List (Fin d)}

theorem cluster (p : FlareCut.Balanced A) (c : Monkbird.Closed A M R)
    (y : R i) (b : Solo A i) : ∃ s, Cluster A M R s := by
  let s := (List.finRange d).filter (fun x => decide (R x ∧ Solo A x))
  have m (x) : x∈s ↔ R x ∧ Solo A x := by simp [s]
  refine ⟨s,List.length_pos_of_mem ((m i).mpr ⟨y,b⟩),
    List.filter_sublist.nodup (List.nodup_finRange d),fun k t => ((m k).mp t).1,
    fun k t => ((m k).mp t).2,?_⟩
  intro x g j f
  exact (m j).mpr ⟨c x ((m x).mp g).1 _ f,Monkbird.mixed p f⟩

theorem smallest (h : Cluster A M R s) :
    ∃ t, Cluster A M R t ∧ ∀ v, Cluster A M R v → t.length≤v.length := by
  suffices ∀ n, ∀ v : List (Fin d), Cluster A M R v → v.length=n →
      ∃ t, Cluster A M R t ∧ ∀ w, Cluster A M R w → t.length≤w.length from
    this _ s h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v y a
    by_cases e : ∃ t, Cluster A M R t ∧ t.length<n
    · obtain ⟨t,r,b⟩ := e
      exact ih _ b t r rfl
    exact ⟨v,y,fun t r => Nat.le_of_not_gt fun b => e ⟨t,r,by omega⟩⟩

theorem linked (h : Cluster A M R s)
    (l : ∀ t, Cluster A M R t → s.length≤t.length) :
    Malkoha.Links (fun i j => Monkbird.Arrow A M (s.get i) (s.get j)) := by
  rintro r ⟨i,y⟩ a
  let p (x : Fin d) := decide (∃ j, r j ∧ s.get j=x)
  let t := s.filter p
  have e (x) : x∈t ↔ x∈s ∧ ∃ j, r j ∧ s.get j=x := by simp [t,p]
  have b : Cluster A M R t := by
    refine ⟨List.length_pos_of_mem ((e _).mpr ⟨s.get_mem i,i,y,rfl⟩),
      List.filter_sublist.nodup h.diff,fun x z => h.inside x ((e x).mp z).1,
      fun x z => h.mixed x ((e x).mp z).1,?_⟩
    intro x z k b
    obtain ⟨m,j,u,rfl⟩ := (e x).mp z
    obtain ⟨v,rfl⟩ := List.mem_iff_get.mp (h.shut _ m _ b)
    exact (e _).mpr ⟨s.get_mem v,v,a _ _ u b,rfl⟩
  have eq : t=s := List.filter_sublist.eq_of_length_le (l t b)
  intro k
  have m : s.get k∈t := by rw [eq];exact s.get_mem k
  obtain ⟨j,x,g⟩ := (e _).mp m |>.2
  exact Malkoha.indices h.diff j k g ▸ x

end Ternary.Puffleg
