import Ternary.SeaparrotOther

/-! Every surviving nonzero column in a short dependence has an identical partner. -/
namespace Ternary.Seaparrot
open Lower Chart
set_option maxHeartbeats 3440000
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
variable {o : Nat} {D P : List (Box o)} {g : Fin o → Fin d}
open Tody
variable {J : List (Fin d)}
open Turaco
variable {n : Nat} {K : List (Fin o)}
variable {k l : Fin d}
open Woodsnipe
open Fairybird
variable {w : Window d}
theorem unique (r : Critical A M) (s : J.Nodup) (q : Shields A M Q J)
    (v : Q.length≤2*Turaco.gap A M+5) (m : i∈J)
    (x : k∈J) (y : l∈J) (a : Weka.Spoke A k i) (b : Weka.Spoke A l i) : k=l := by
  apply Classical.byContradiction
  intro e
  have := two_arrows r s m q x a y b e
  have := rent_le A M i
  have := Firefinch.limit Q [(i,none)]
  omega

theorem twin (r : Critical A M) (s : J.Nodup) (q : Shields A M Q J)
    (v : Q.length≤2*Turaco.gap A M+5) (m : i∈J) (a : Lit A M Q i w) :
    ∃ k, k∈J ∧ k≠i ∧ ∀ x, Lit A M Q i x ↔ Lit A M Q k x := by
  obtain ⟨k,y,e,b⟩ := other s m q a
  refine ⟨k,y,e,?_⟩
  intro x
  constructor
  · intro z
    obtain ⟨l,t,g,u⟩ := other s m q z
    obtain rfl := unique r s q v m y t (spoke a b e) (spoke z u g)
    exact u
  intro z
  obtain ⟨l,t,g,u⟩ := other s y q z
  obtain rfl := unique r s q v y m t (spoke b a e.symm) (spoke z u g)
  exact u

/-- Independence is stated without a matrix library, on any set
of distinct nonzero columns after deletion. -/
theorem simple (r : Critical A M) (s : J.Nodup) (b : J≠[])
    (v : Q.length≤2*Turaco.gap A M+5)
    (n : ∀ i∈J, ∃ w, Lit A M Q i w)
    (h : ∀ i∈J, ∀ k∈J, (∀ w, Lit A M Q i w ↔ Lit A M Q k w) → i=k) :
    ∃ w, Odd A M J w ∧ Active.count Q w=0 := by
  apply Classical.byContradiction
  intro z
  have q : Shields A M Q J := fun w e => Nat.pos_of_ne_zero fun t => z ⟨w,e,t⟩
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil J b
  obtain ⟨w,p⟩ := n i m
  obtain ⟨k,y,e,g⟩ := twin r s q v m p
  exact e (h i m k y g).symm

end Ternary.Seaparrot
