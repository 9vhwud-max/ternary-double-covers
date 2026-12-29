import Ternary.StorkBudgets

/-! Nine columns fixed before the deleting boxes, with explicit disjoint banks. -/
namespace Ternary.Stork
open Lower Chart
set_option maxHeartbeats 3580000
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
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
open Flyeater
variable {q₀ w₀ w s m a : Nat}
open Thrush
variable {n t : Nat}
open Whiteeye
variable {g : Nat}
def capacity (d : Nat) := if d=10 then 60 else if d=11 then 66 else 16

def tariff (d : Nat) := if d=10 then 8 else 16

def left (d q : Nat) := capacity d-tariff d*q

theorem nine_fixed (p : Double A) (t : A.length≤2^d) (a : 10≤d) (b : d≤12) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=9 ∧
      Stair A [] [] (fun q w => tariff d*q+w<capacity d) J := by
  have y : 0<capacity d := by unfold capacity;split <;> first | decide | (split <;> decide)
  have z : tariff d*0+0<capacity d := by simpa using y
  rcases (show d=10 ∨ d=11 ∨ d=12 by omega) with h|h|h
  · apply tens p t h z
    intro q w u
    simp [Thrush.bill,Thrush.price,h,tariff,capacity] at u ⊢
    omega
  · apply elevens p t h z
    intro q w u
    simp [Thrush.bill,Thrush.price,h,tariff,capacity] at u ⊢
    omega
  apply twelves p t h z
  intro q w u
  simp [Thrush.bill,Thrush.price,h,tariff,capacity] at u ⊢
  omega

theorem packing9 (p : Double A) (t : A.length≤2^d) (a : 10≤d) (b : d≤12) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=9 ∧
      ∀ Q : List (Box d), ∃ Z : List (Window d),
      Banks A [] Q [] (left d Q.length) J Z ∧ Z.Nodup ∧ Z.length=9*left d Q.length := by
  obtain ⟨J,s,e,v⟩ := nine_fixed p t a b
  refine ⟨J,s,e,?_⟩
  intro Q
  obtain ⟨Z,l,h,u⟩ := simultaneous v (Q:=Q) (n:=left d Q.length)
    (fun _ m => by unfold left at m;omega)
  exact ⟨Z,l,h,by rw [u,e]⟩

end Ternary.Stork
