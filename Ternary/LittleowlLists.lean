import Ternary.TailorbirdRich

/-! Evaluate an actual projected colour class on double-star rows. -/
namespace Ternary.Littleowl
open Lower Chart
set_option maxHeartbeats 3720000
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
open Clapperrail
open Scarletwing
open Tailorbird
open Parrotbill Woodswallow
variable {B₂ : List (Box (d+2))} {i₂ : Fin (d+2)} {j₁ : Fin (d+1)} {v₃ : Fin 3}
variable {F₂ : Fin (d+2) → Window (d+2) → Prop} {x₂ : Window (d+2)}
/-- Actual boxes of colour v on the first named axis with a singleton
on the second, projected away from those two axes. -/
def pairs (B : List (Box (d+2))) (i : Fin (d+2)) (j : Fin (d+1)) (v : Fin 3) :=
  singles (column B i v) j

def padAt (D : List (Box d)) (i : Fin (d+1)) :=
  D.map fun b => extendAt b i (Side.one 0)

def lifted (B : List (Box (d+2))) (i : Fin (d+2)) (j : Fin (d+1)) (v : Fin 3) :=
  padAt (padAt (pairs B i j v) j) i

theorem population : (lifted B₂ i₂ j₁ v₃).length=(pairs B₂ i₂ j₁ v₃).length := by
  simp [lifted,padAt]

theorem restored {x : Window (d+1)} (y : axis x j₁=none) (T : List (Box (d+1))) :
    Active.count (padAt (singles T j₁) j₁) x=Active.count T x := by
  obtain ⟨w,a⟩ := peel x j₁
  rw [y] at a
  subst x
  rw [count_cut,count_cut]
  exact congrArg (fun U => Active.count U w) (Woodswallow.pad _ _)

end Ternary.Littleowl
