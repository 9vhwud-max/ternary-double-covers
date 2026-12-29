import Ternary.LittleowlLists

/-! All forward colours are odd and all reverse colours are even on the same row. -/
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
theorem odd_iff (p : FlareCut.Balanced B₂) (z : Active.count B₂ x₂=0)
    (h : axis x₂ i₂=none) (r : axis x₂ (old i₂ j₁)=none) (v : Fin 3) :
    Active.count (lifted B₂ i₂ j₁ v) x₂%2=1 ↔ Pressure B₂ i₂ x₂ := by
  obtain ⟨y,a⟩ := peel x₂ i₂
  rw [h] at a
  subst x₂
  rw [old_window] at r
  rw [count_cut] at z
  change Active.count (singles B₂ i₂) y=0 at z
  rw [Weka.exact_test p, count_cut]
  change Active.count (singles (padAt (padAt (pairs B₂ i₂ j₁ v) j₁) i₂) i₂) y%2=1 ↔ _
  unfold padAt
  rw [Woodswallow.pad]
  change Active.count (padAt (singles (column B₂ i₂ v) j₁) j₁) y%2=1 ↔ _
  rw [restored r,common p z v]
  exact ⟨fun e => ⟨z,e⟩,fun e => e.2⟩

theorem odd (p : Double B₂) (f : ChoiceRows B₂ F₂)
    (y : Fan B₂ F₂ i₂ (old i₂ j₁) x₂) (v : Fin 3) :
    Active.count (lifted B₂ i₂ j₁ v) x₂%2=1 := by
  have b := f.valid _ _ y.1
  exact (odd_iff (of_double p).balanced b.2.1 b.1 y.2.1 v).mpr b

theorem even (p : Double B₂) (f : ChoiceRows B₂ F₂)
    (y : Fan B₂ F₂ (old i₂ j₁) i₂ x₂) (v : Fin 3) :
    Active.count (lifted B₂ i₂ j₁ v) x₂%2=0 := by
  have b := f.valid _ _ y.1
  have u := odd_iff (of_double p).balanced b.2.1 y.2.1 b.1 v
  have t := mt u.mp y.2.2
  omega

end Ternary.Littleowl
