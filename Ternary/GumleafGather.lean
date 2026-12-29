import Ternary.CardinalWidth

/-! Join row families, preserving the two kinds of deletion. -/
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
/-- A row family that can be removed by two simultaneous lists. -/
def Erasable (P : Window d → Prop) (q w : Nat) :=
  ∃ (Q : List (Box d)) (Z : List (Window d)),
    Q.length≤q ∧ Z.length≤w ∧ ∀ x, P x → Active.count Q x=0 → x∈Z

theorem reduce (h : Erasable P q w) (a : ∀ x, L₁ x → P x)
    (y : q≤t) (z : w≤v) : Erasable L₁ t v := by
  obtain ⟨Q,Z,e,f,g⟩ := h
  exact ⟨Q,Z,by omega,by omega,fun x p => g x (a x p)⟩

theorem gather (K : List (Fin d)) (h : ∀ i∈K, Erasable (F i) q w) :
    Erasable (fun x => ∃ i∈K, F i x) (K.length*q) (K.length*w) := by
  induction K with
  | nil => exact ⟨[],[],by simp⟩
  | cons i K ih =>
    obtain ⟨B,Y,e,f,g⟩ := h i List.mem_cons_self
    obtain ⟨Q,Z,s,t,l⟩ := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    refine ⟨B++Q,Y++Z,?_,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul];omega
    · rw [List.length_append,List.length_cons,Nat.succ_mul];omega
    rintro x ⟨j,m,p⟩ y
    rw [Stilts.append] at y
    rcases List.mem_cons.mp m with rfl|a
    · exact List.mem_append.mpr (.inl (g _ p (by omega)))
    exact List.mem_append.mpr (.inr (l _ ⟨j,a,p⟩ (by omega)))

theorem survivor (h : ¬Erasable P q w) (e : Q.length≤q) (f : W.length≤w) :
    ∃ x, P x ∧ Active.count Q x=0 ∧ x∉W := by
  apply Classical.byContradiction
  intro a
  exact h ⟨Q,W,e,f,fun x p z => Classical.byContradiction fun m => a ⟨x,p,z,m⟩⟩

theorem occurs (h : ¬Erasable P q w) : ∃ x, P x := by
  obtain ⟨x,p,_⟩ := survivor h (Q:=[]) (W:=[]) (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨x,p⟩

end Ternary.Gumleaf
