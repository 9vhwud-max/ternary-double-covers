import Ternary.LongspurSplit

/-! At a leaf the pin certificate becomes an actual list. -/
namespace Ternary.Bluefinch
open Lower Chart
set_option maxHeartbeats 3670000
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
open Longspur
def Miss (A : List (Box d)) (J : List (Fin d)) (x : Window d) :=
  Active.count A x=0 ∧ (∃ j∈J, axis x j=none) ∧ ∀ i∈J, ¬Pressure A i x

def Protected (A : List (Box d)) (J : List (Fin d))
    (W : List (Window d)) (P : Window d → Prop) :=
  ∀ x, Miss A J x → P x ∨ x∈W

theorem restrict (h : Protected L (J.map (old j)) Y R) (u : Cut) :
    Protected (takeCut L j u) J (rows Y j u) (fun x => R (extendAt x j u)) := by
  rintro x ⟨z,⟨l,m,s⟩,b⟩
  have a : Miss L (J.map (old j)) (extendAt x j u) := by
    refine ⟨by rw [count_cut];exact z,
      ⟨old j l,List.mem_map.mpr ⟨l,m,rfl⟩,(old_window _ _ _ _).trans s⟩,?_⟩
    intro k v p
    obtain ⟨i,c,rfl⟩ := List.mem_map.mp v
    exact b i c (Wheatears.restrict_pressure p)
  rcases h _ a with y|y
  · exact .inl y
  exact .inr (List.mem_map.mpr ⟨extendAt x j u,List.mem_filter.mpr ⟨y,by simp [at_new]⟩,cancel x⟩)

theorem base (f : LowStar d b c) (p : FlareCut.Balanced A)
    (m : J.length=d) (n : J.Nodup) (h : Guard J P q) (t : Protected A J W P) :
    b≤A.length+q+c*W.length := by
  obtain ⟨D,e,v⟩ := leaf h m n
  have g : Leaks A D J W := by
    intro x z y l a
    rcases t x ⟨z,l,a⟩ with w|w
    · have := v x w;omega
    exact w
  have := f A D J W p m n g
  omega

end Ternary.Bluefinch
