import Ternary.BristlebirdGains

/-! A smallest nonempty predecessor-closed subset in any finite directed graph. -/
namespace Ternary.Cardinal
open Lower Chart
set_option maxHeartbeats 3640000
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
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
/-- Closed against all incoming edges. No restriction on edges leaving the list. -/
structure Source (E : Fin d → Fin d → Prop) (s : List (Fin d)) : Prop where
  used : 0<s.length
  diff : s.Nodup
  shut : ∀ j∈s, ∀ i, E i j → i∈s

theorem initial (E : Fin d → Fin d → Prop) (a : 0<d) :
    Source E (List.finRange d) :=
  ⟨by simpa using a,List.nodup_finRange d,fun _ _ i _ => List.mem_finRange i⟩

theorem shortest (h : Source E J) :
    ∃ K, Source E K ∧ K⊆J ∧ ∀ t, Source E t → t⊆K → K.length≤t.length := by
  suffices ∀ n, ∀ v : List (Fin d), Source E v → v.length=n →
      ∃ K, Source E K ∧ K⊆v ∧ ∀ t, Source E t → t⊆K → K.length≤t.length from
    this _ J h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v y a
    by_cases e : ∃ t, Source E t ∧ t⊆v ∧ t.length<n
    · obtain ⟨t,r,f,b⟩ := e
      obtain ⟨K,g,u,q⟩ := ih _ b t r rfl
      exact ⟨K,g,fun _ z => f (u z),q⟩
    exact ⟨v,y,fun _ m => m,fun t r f => Nat.le_of_not_gt fun b => e ⟨t,r,f,by omega⟩⟩

end Ternary.Cardinal
