import Ternary.StiltsShadow

/-! Each actual pressure is witnessed at a hole and all directions are determined there. -/
namespace Ternary.Stilts
open Lower Chart
set_option maxHeartbeats 3270000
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
theorem contrast (r : Weka.Guard A X) (e : (i,none)∈X) (z : mass id A X=0)
    (c : Fires A X i) : Contrast (shadow A i) [] X := by
  obtain ⟨x,t,b⟩ := c
  refine ⟨fun _ a g => clear r e z a g,x,t,?_⟩
  rw [active r.even e z t,yes b]
  exact Nat.one_ne_zero

theorem meet (r : Weka.Guard A X) (e : (i,none)∈X) (z : mass id A X=0)
    (c : Fires A X i) (h : Short M Y) (b : Aligned Y X) :
    ∃ y x, Along Y y ∧ Along X x ∧ Coincide Y y x ∧
      Active.count M y=0 ∧ Weka.Pressure A i x := by
  obtain ⟨y,x,u,w,g,v,q⟩ := joint b h (contrast r e z c)
  refine ⟨y,x,u,w,g,v,?_⟩
  rw [active r.even e z w] at q
  exact Classical.byContradiction (fun a => q (no a))

theorem on_hole (r : Weka.Guard A X) (e : (i,none)∈X) (z : mass id A X=0)
    (h : Short M X) (g : Matched A M X) (c : Fires A X i) :
    ∃ x, Signal A M X x ∧ Weka.Pressure A i x := by
  obtain ⟨y,x,u,w,k,v,p⟩ := meet r e z c h (fun _ => Iff.rfl)
  obtain rfl := along_eq u w k
  exact ⟨_,signal h z g u v,p⟩

theorem determined {k : Fin d} (r : Weka.Guard A X) (e : (i,none)∈X) (f : (k,none)∈X)
    (z : mass id A X=0) (h : Short M X) (g : Matched A M X)
    (b : ∀ w, Signal A M X w → (Weka.Pressure A i w ↔ Weka.Pressure A k w)) :
    ∀ w, Along X w → (Weka.Pressure A i w ↔ Weka.Pressure A k w) := by
  intro w a
  have m := Tinkerbird.unique (A:=shadow A i) (B:=shadow A k) h
    (fun x t y => (clear r e z t y).trans (clear r f z t y).symm)
    (fun x t v => by rw [active r.even e z t,active r.even f z t,
      propext (b _ (signal h z g t v))]) w a
  rw [active r.even e z a,active r.even f z a] at m
  constructor
  · intro t
    exact Classical.byContradiction (fun u => Nat.one_ne_zero ((yes t).symm.trans (m.trans (no u))))
  intro t
  exact Classical.byContradiction (fun u => Nat.one_ne_zero ((yes t).symm.trans (m.symm.trans (no u))))

end Ternary.Stilts
