import Ternary.WhistlerPair

/-! Find the most expensive mixture separately for each possible cut size. -/
namespace Ternary.Clapperrail
open Lower Chart
set_option maxHeartbeats 3690000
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
open Bluefinch
open Whistler
variable {U₀ : Nat → Nat → Prop}
/-- All strict pressure arrows that survive every permitted mixture. -/
def Wall (A : List (Box d)) (F : Fin d → Window d → Prop) (U₀ : Nat → Nat → Prop)
    (i j : Fin d) := ∀ q w, U₀ q w → Hard A F q w i j

def Cost (k c q w : Nat) := 2^k*q+c*w

def Fits (d r m c : Nat) (U₀ : Nat → Nat → Prop) :=
  ∀ q w, U₀ q w → Toll d r m c ((d-r)*(r*Cost (d-r) c q w))

theorem maximum (v : Nat → Nat → Nat) (a : U₀ 0 0) (l : ∀ q w, U₀ q w → v q w≤n) :
    ∃ q w, U₀ q w ∧ ∀ i j, U₀ i j → v i j≤v q w := by
  induction n with
  | zero => exact ⟨0,0,a,fun i j z => Nat.le_trans (l i j z) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases y : ∃ q w, U₀ q w ∧ v q w=n+1
    · obtain ⟨q,w,u,h⟩ := y
      exact ⟨q,w,u,fun i j z => by rw [h];exact l i j z⟩
    apply ih
    intro i j z
    have := l i j z
    have : v i j≠n+1 := fun e => y ⟨i,j,z,e⟩
    omega

theorem price_max (a : U₀ 0 0) (l : 1≤r) (h : r<d) (y : Fits d r m c U₀) :
    ∃ t, Toll d r m c ((d-r)*(r*t)) ∧ ∀ i j, U₀ i j → Cost (d-r) c i j≤t := by
  let b := Treepipit.value r
  let e := Treepipit.extra r
  have v (i j) (z : U₀ i j) : Cost (d-r) c i j≤
      b*4^(d-r)+e*3^(d-r)+(b-1)*4^(d-r)+(e+1)*3^(d-r) := by
    have f := y _ _ z
    have t := Nat.le_mul_of_pos_left (Cost (d-r) c i j) l
    have s := Nat.le_mul_of_pos_left (r*Cost (d-r) c i j) (show 0<d-r by omega)
    simp only [Toll] at f
    unfold b e
    omega
  obtain ⟨q,w,u,t⟩ := maximum _ a v
  exact ⟨_,y q w u,t⟩

end Ternary.Clapperrail
