import Ternary.GumleafGather

/-! One fixed entering axis withstands every allowed deletion. -/
namespace Ternary.Gumleaf
open Lower Chart
set_option maxHeartbeats 3650000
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
structure ChoiceRows (A : List (Box d)) (F : Fin d → Window d → Prop) : Prop where
  valid : ∀ i x, F i x → Pressure A i x
  total : ∀ x, Active.count A x=0 → ∃ i, F i x

theorem full (p : Double A) : ChoiceRows A (Pressure A) :=
  ⟨fun _ _ z => z,(of_double p).serves⟩

/-- Rows entering J with the designated pivot i and no pressure in J. -/
def Entry (A : List (Box d)) (F : Fin d → Window d → Prop)
    (J : List (Fin d)) (i : Fin d) (x : Window d) :=
  F i x ∧ (∃ j∈J, axis x j=none) ∧ ∀ j∈J, ¬Pressure A j x

theorem bridge (p : Double A) (c : ChoiceRows A F) (h : J.Nodup)
    (l : 1≤J.length) (b : J.length≤8)
    (g : Room d J.length A.length ((d-J.length)*q) ((d-J.length)*w)) :
    ∃ i, i∉J ∧ ¬Erasable (Entry A F J i) q w := by
  apply Classical.byContradiction
  intro u
  obtain ⟨K,s,z⟩ := Pintail.remainder h
  have y (i) (_ : i∈K) : Erasable (Entry A F J i) q w := by
    apply Classical.byContradiction
    intro a
    obtain ⟨x,v,_,e⟩ := occurs a
    exact u ⟨i,fun m => e i m (c.valid _ _ v),a⟩
  obtain ⟨Q,W,e,f,m⟩ := gather K y
  rw [s] at e f
  obtain ⟨x,v,a,t,r,o⟩ := exit_row p h rfl l b (widen (Nat.le_refl _) e f g)
  obtain ⟨i,i₁⟩ := c.total x v
  exact t (m _ ⟨i,z _ (fun j => o i j (c.valid _ _ i₁)),i₁,r,o⟩ a)

end Ternary.Gumleaf
