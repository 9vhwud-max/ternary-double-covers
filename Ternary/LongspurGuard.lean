import Ternary.GumleafHard

/-! A certificate that keeps the free star of a nominated axis. -/
namespace Ternary.Longspur
open Lower Chart
set_option maxHeartbeats 3660000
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
open Cardinal
variable {n a t v : Nat} {P L₁ : Window d → Prop} {F : Fin d → Window d → Prop}
open Gumleaf
variable {S T : Window d → Prop} {R : Window (d+1) → Prop}
/-- Unrestricted products cost two. A product used only at a star on
one axis outside the retained set costs just one. -/
inductive Guard (J : List (Fin d)) : (Window d → Prop) → Nat → Prop where
  | whole {P : Window d → Prop} (D : List (Box d))
      (h : ∀ x, P x → 0<Active.count D x) : Guard J P (2*D.length)
  | pinned {P : Window d → Prop} (i : Fin d) (e : i∉J) (D : List (Box d))
      (h : ∀ x, P x → axis x i=none ∧ 0<Active.count D x) : Guard J P D.length
  | join {P S T : Window d → Prop} {q w : Nat} (l : Guard J S q) (r : Guard J T w)
      (z : ∀ x, P x → S x ∨ T x) : Guard J P (q+w)

theorem empty (h : ∀ x, ¬P x) : Guard J P 0 :=
  .whole [] (fun x y => False.elim (h x y))

theorem leaf (h : Guard J P q) (v : J.length=d) (n : J.Nodup) :
    ∃ D : List (Box d), 2*D.length≤q ∧ ∀ x, P x → 0<Active.count D x := by
  induction h with
  | whole D z => exact ⟨D,Nat.le_refl _,z⟩
  | pinned i e => exact False.elim (e (entire v n i))
  | join _ _ z a b =>
    obtain ⟨D,e,f⟩ := a
    obtain ⟨Q,g,r⟩ := b
    refine ⟨D++Q,by rw [List.length_append];omega,?_⟩
    intro x p
    rw [Stilts.append]
    rcases z x p with l|l
    · have := f _ l;omega
    have := r _ l;omega

end Ternary.Longspur
