import Ternary.TinamousDescent

/-! An actual closed strongly connected block inside the traced instance and its lift. -/
namespace Ternary.Ptarmigan
open Lower Chart
set_option maxHeartbeats 3160000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
open Bullfinch
variable {e : Nat} {D Q : List (Box e)} {g : Fin e → Fin d}
open Tinamous Songlark
/-- One failed list, one map, one common mask list, and actual prices on all closed mixed blocks. -/
structure Reduction (A : List (Box d)) (D Q : List (Box e)) (g : Fin e → Fin d) : Prop where
  chain : Trace D A g
  bad : Stress D Q
  active : ∀ i, Solo D i → Core A 3 (g i)
  exists_axis : ∃ i, Solo D i
  quotes : ∀ m, ∀ b : Fin m → Fin e, Block D b → (∀ i, Solo D (b i)) →
    Goldeneye.Alarm (Songlark.toll b D Q)

theorem reduce (h : Danger A 3) :
    ∃ e, ∃ D Q : List (Box e), ∃ g, Reduction A D Q g := by
  obtain ⟨e,D,Q,g,t,s,u⟩ := h
  refine ⟨e,D,Q,g,t,s,u,?_,fun _ _ b a => (simultaneous s b a).2⟩
  apply Classical.byContradiction
  intro w
  exact s.fails (Monal.pure s.even fun i r => w ⟨i,r⟩)

structure Island (A : List (Box d)) (D Q : List (Box e)) (g : Fin e → Fin d)
    (b : Fin n → Fin e) : Prop where
  witness : Reduction A D Q g
  shut : Block D b
  mixed : ∀ i, Solo D (b i)
  connected : Strong D b
  original : Strong A (fun i => g (b i))
  original_axes : ∀ i, Core A 3 (g (b i))
  distinct : ∀ i j, g (b i)=g (b j) → i=j
  alarm : Goldeneye.Alarm (Songlark.toll b D Q)
  large : 5≤n
  fits : n≤d

theorem island (r : Reduction A D Q g) : ∃ n, ∃ b : Fin n → Fin e, Island A D Q g b := by
  obtain ⟨n,b,c,v,h⟩ := Malkoha.terminal r.bad.even r.exists_axis
  have p := r.quotes n b c v
  have a : ∀ i j, g (b i)=g (b j) → i=j :=
    fun i j t => c.inj i j (Tinamous.injective r.chain _ _ t)
  refine ⟨n,b,r,c,v,h,Tinamous.pressure r.chain h,fun i => r.active _ (v i),a,
    p,Goldeneye.bound p,?_⟩
  have t := width ((injective_map (fun i => g (b i)) a _).mpr (List.nodup_finRange n))
  simpa using t

end Ternary.Ptarmigan
