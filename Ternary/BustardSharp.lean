import Ternary.BustardClusters

/-! Five projected occurrences at a missing corner can be attained. -/
namespace Ternary.Bustard
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

def hook : List (Box 3) :=
  [(.omitOne 2,.omitOne 0,.omitOne 0,()),
   (.omitOne 0,.omitOne 1,.omitOne 0,()),
   (.omitOne 0,.omitOne 2,.omitOne 0,()),
   (.omitOne 1,.omitOne 0,.omitOne 1,()),
   (.omitOne 1,.omitOne 0,.omitOne 2,())]

def rowData (C : List (Box 3)) (a : Fin 3) :=
  [cell C () a 0,cell C () a 1,cell C () a 2]

def tableData (C : List (Box 3)) :=
  [rowData C 0,rowData C 1,rowData C 2]

theorem sharp : Panel hook ∧ Twice hook ∧ Panel3 hook ∧ avoids hook 0 0 ∧
    total hook (fun u => foot u ())=5 ∧ tableData hook=[[0,3,3],[2,2,2],[2,3,3]] := by
  refine ⟨Drongo.certify (by decide +kernel),Drongo.verified (by decide +kernel),?_,?_,
    by decide,by decide⟩
  · have p : ∀ u∈hook, zed u.1=0 ∧ zed u.2.1=0 ∧ zed u.2.2.1=0 := by
      intro u m
      have f : hook.all (fun t => decide (zed t.1=0 ∧ zed t.2.1=0 ∧ zed t.2.2.1=0))=true :=
        by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp f u m)
    refine ⟨fun u m => (p u m).1,?_,?_⟩
    · intro u m;obtain ⟨w,s,rfl⟩ := List.mem_map.mp m;exact (p w s).2.1
    intro u m;obtain ⟨w,s,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,g,rfl⟩ := List.mem_map.mp s;exact (p v g).2.2
  intro u m
  have f : hook.all (fun t => decide (t.1=.omitOne 0 ∨ t.2.1=.omitOne 0))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp f u m)

end Ternary.Bustard
