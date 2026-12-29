import Ternary.SeaparrotTwin

/-! Lift the stronger mixed and unrestricted bounds to the original cover. -/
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
theorem lift (t : Tinamous.Trace D A g) (r : Critical D P)
    (s : K.Nodup) {i : Fin o} (m : i∈K)
    (v : Q.length≤2*Turaco.gap D P+2+unit (Solo D i)) :
    ∃ x, Odd A [] (K.map g) x ∧ Active.count Q x=0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨B,l,b⟩ := Hatchetwing.transfer (P:=P) t Q
  have q : Shields A [] Q (K.map g) :=
    fun w e => Nat.pos_of_ne_zero fun z => h ⟨w,e,z⟩
  have := sharpen r s m (b _ q)
  omega

theorem all (t : Tinamous.Trace D A g) (r : Critical D P) :
    Hatchetwing.Sturdy A g (2*Turaco.gap D P+2) := by
  intro Q h K s b
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil K b
  exact lift t r s m (by omega)

theorem active (t : Tinamous.Trace D A g) (r : Critical D P)
    {f : Fin n → Fin o} (b : ∀ i j, f i=f j → i=j) (v : ∀ i, Solo D (f i)) :
    Hatchetwing.Sturdy A (g ∘ f) (2*Turaco.gap D P+3) := by
  intro Q h J a c
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil J c
  have s := (injective_map f b _).mpr a
  have y := lift t r s (Q:=Q) (i:=f i) (List.mem_map.mpr ⟨i,m,rfl⟩)
    (by rw [yes (v i)];exact h)
  simpa only [List.map_map] using y

theorem necessary (h : Double A) (z : A.length≤2^d) :
    ∃ n, ∃ f : Fin n → Fin d, Hatchetwing.Hard A f ∧ Hatchetwing.Sturdy A f 3 := by
  obtain ⟨o,D,P,g,t,r⟩ := Tody.double h z
  obtain ⟨n,f,b⟩ := Hatchetwing.original (Tinamous.Trace.same (D:=D)) r
  have a : ∀ i j, (g ∘ f) i=(g ∘ f) j → i=j :=
    fun i j e => b.inj i j (Tinamous.injective t _ _ e)
  have u := active t r b.inj (fun i => (b.axes i).1)
  have y : n≤d := by
    have m := Songlark.width ((injective_map (g ∘ f) a _).mpr (List.nodup_finRange n))
    simpa using m
  exact ⟨n,g ∘ f,⟨b.size,y,a,fun i => Hatchetwing.core t (b.axes i),
    Tinamous.pressure t b.paths,b.failure,fun Q c => u Q (by omega)⟩,fun Q c => u Q (by omega)⟩

end Ternary.Seaparrot
