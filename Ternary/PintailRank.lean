import Ternary.PintailSelect

/-! Every nonempty binary sum has a surviving witness with exactly one hit. -/
namespace Ternary.Pintail
open Lower Chart
set_option maxHeartbeats 3510000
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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
theorem dark (a : ∀ k∈K, ¬Pressure A k x) : Stilts.hits A K x=0 := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    have y := ih (fun j v => a j (List.mem_cons_of_mem _ v))
    unfold Stilts.hits at y ⊢
    rw [total_cons,y,no (a _ List.mem_cons_self)]

theorem exactly_one (s : K.Nodup) (m : i∈K) (p : Pressure A i x)
    (t : ∀ k∈K, Pressure A k x → k=i) : Stilts.hits A K x=1 := by
  induction K with
  | nil => contradiction
  | cons j K ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp s
    have h : ∀ k∈K, Pressure A k x → k=i := fun k v => t k (List.mem_cons_of_mem _ v)
    rcases List.mem_cons.mp m with rfl|g
    · have z := dark (A:=A) (K:=K) (x:=x) (fun k v u => a ((h k v u) ▸ v))
      unfold Stilts.hits at z ⊢
      rw [total_cons,z,yes p]
    have v := ih b g h
    have l : ¬Pressure A j x := fun u => a ((t j List.mem_cons_self u).symm ▸ g)
    unfold Stilts.hits at v ⊢
    rw [total_cons,v,no l]

theorem independent (h : Isolates A D q J) (l : K ⊆ J) (s : K.Nodup)
    (b : K≠[]) (t : Q.length≤q) :
    ∃ x, Turaco.Odd A D K x ∧ Active.count Q x=0 ∧ Stilts.hits A K x=1 := by
  obtain ⟨x,y,z,i,m,p,g⟩ := h K l b Q t
  have v := exactly_one s m p g
  exact ⟨x,⟨p.2.1,y,by rw [v]⟩,z,v⟩

end Ternary.Pintail
