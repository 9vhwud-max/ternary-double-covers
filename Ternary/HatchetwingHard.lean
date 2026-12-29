import Ternary.HatchetwingSturdy

/-! Simultaneous strong connectivity, price failure and erasure resistance on original axes. -/
namespace Ternary.Hatchetwing
open Lower Chart
set_option maxHeartbeats 3400000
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
/-- A witness given in original coordinates only. -/
structure Hard (A : List (Box d)) (f : Fin n → Fin d) : Prop where
  size : 5≤n
  fits : n≤d
  inj : ∀ i j, f i=f j → i=j
  axes : ∀ i, Woodswallow.Core A 3 (f i)
  paths : Malkoha.Strong A f
  failure : ¬Goldeneye.Secure n
  rank : Sturdy A f 2

theorem original (t : Tinamous.Trace D A g) (r : Critical D P) :
    ∃ n, ∃ f : Fin n → Fin d, Hard A f := by
  have z : D.length+P.length<2^o+live D := by
    have := r.active
    have := r.small
    unfold live
    split <;> omega
  obtain ⟨_,_,_,f,n,b,h⟩ := Ptarmigan.trace (Tinamous.descent r.even r.paid z)
  let F := fun i => f (b i)
  have a : ∀ i j, (g ∘ F) i=(g ∘ F) j → i=j :=
    fun i j e => h.distinct i j (Tinamous.injective t _ _ e)
  refine ⟨n,g ∘ F,h.large,?_,a,fun i => core t (h.original_axes i),
    Tinamous.pressure t h.original,fun c => c _ h.alarm,?_⟩
  · have m := Songlark.width ((injective_map (g ∘ F) a _).mpr (List.nodup_finRange n))
    simpa using m
  · intro Q l
    exact active_axes t r h.distinct (fun i => (h.original_axes i).1) Q (by omega)

theorem necessary (h : Double A) (z : A.length≤2^d) :
    ∃ n, ∃ f : Fin n → Fin d, Hard A f := by
  obtain ⟨_,_,_,_,t,r⟩ := Tody.double h z
  exact original t r

theorem sufficient (h : Double A)
    (s : ∀ n, 5≤n → n≤d → ∀ f : Fin n → Fin d,
      (∀ i j, f i=f j → i=j) → (∀ i, Woodswallow.Core A 3 (f i)) →
      Malkoha.Strong A f → Goldeneye.Secure n ∨ ¬Sturdy A f 2) :
    2^d<A.length := by
  apply Nat.lt_of_not_ge
  intro z
  obtain ⟨n,f,v⟩ := necessary h z
  exact (s n v.size v.fits f v.inj v.axes v.paths).elim v.failure (fun e => e v.rank)

end Ternary.Hatchetwing
