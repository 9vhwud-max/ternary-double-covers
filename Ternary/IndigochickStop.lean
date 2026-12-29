import Ternary.FruitdoveUnique

/-! Read compulsory triangle stars from the actual sides. -/
namespace Ternary.Indigochick
open Lower Chart
set_option maxHeartbeats 4020000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
def Stop (a b p : Box d) (k : Fin d) : Prop :=
  ¬Meet (axis a k) (axis b k) (axis p k)

def DoubleStop (a b p : Box d) : Prop :=
  ∃ j k, j≠k ∧ Stop a b p j ∧ Stop a b p k

theorem physical (v : ∀ i, Meet (axis a i) (axis b i) (axis p i)) :
    Triple a b p := by
  induction d with
  | zero => exact ⟨(),Nat.one_ne_zero,Nat.one_ne_zero,Nat.one_ne_zero⟩
  | succ d ih =>
    obtain ⟨s,a⟩ := a
    obtain ⟨t,b⟩ := b
    obtain ⟨u,p⟩ := p
    exact tail (v 0) (ih (a:=a) (b:=b) (p:=p) (fun i => v i.succ))

theorem stop_exists (h : CometCore.Twice L) (r : Apex L a b p x) : ∃ k, Stop a b p k := by
  obtain ⟨u,v,w,e,f,g,_⟩ := r
  apply Classical.byContradiction
  intro t
  exact apart h u v w e f g (physical (fun i => Classical.byContradiction fun c => t ⟨i,c⟩))

theorem star (s : Stop a b p k) (m : Remnant a b p x) : axis x k=none :=
  lock s (marked.mp m.1 k) (m.2.imp (fun a => marked.mp a k) (fun b => marked.mp b k))

theorem site (s : Stop a b p k) (r : Apex L a b p x) :
    axis x k=none ∧ axis (plan a b) k≠none := by
  rw [instruction]
  obtain ⟨_,_,_,_,_,_,⟨i,j,l⟩,_⟩ := r
  exact block s (marked.mp i k) (marked.mp j k) (marked.mp l k)

end Ternary.Indigochick
