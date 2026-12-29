import Ternary.BullfinchActual

/-! Record a cut chain with its actual injective coordinate map, not just its size. -/
namespace Ternary.Tinamous
open Lower Chart
set_option maxHeartbeats 3150000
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
/-- A chain of real cuts, with the surviving axes identified in the ancestor. -/
inductive Trace (D : List (Box e)) :
    {d : Nat} → List (Box d) → (Fin e → Fin d) → Prop
  | same : Trace D D id
  | cut {d : Nat} {L : List (Box (d+1))} {g : Fin e → Fin d} (j : Fin (d+1)) (u : Cut) :
    Trace D (takeCut L j u) g → Trace D L (fun i => old j (g i))

theorem injective (h : Trace D A g) : ∀ i r, g i=g r → i=r := by
  induction h with
  | same => exact fun _ _ a => a
  | cut i _ _ ih => exact fun _ _ a => ih _ _ (old_inj i _ _ a)

theorem spoke (h : Trace D A g) {a b : Fin e} (t : Weka.Spoke D a b) :
    Weka.Spoke A (g a) (g b) := by
  induction h with
  | same => exact t
  | cut _ _ _ ih => exact Weka.moves ih

theorem pressure (h : Trace D A g) {a : Fin n → Fin e} (t : Strong D a) :
    Strong A (fun i => g (a i)) :=
  fun r v w => t r v fun i l x b => w i l x (spoke h b)

def Danger (A : List (Box d)) (k : Nat) :=
  ∃ e, ∃ D Q : List (Box e), ∃ g : Fin e → Fin d,
    Trace D A g ∧ Stress D Q ∧ ∀ i, Solo D i → Core A k (g i)

theorem lift (h : Danger (takeCut L j u) k) : Danger L k := by
  obtain ⟨e,D,Q,g,t,b,s⟩ := h
  exact ⟨e,D,Q,_,.cut j u t,b,fun i a => inherit_core (s i a)⟩

theorem first (b : Stress A M) : Danger A 2 := by
  refine ⟨d,A,M,id,.same,b,?_⟩
  intro i a
  cases d with
  | zero => exact Fin.elim0 i
  | succ d => exact ⟨a,fun m => b.fails (light b.below b.even a m)⟩

end Ternary.Tinamous
