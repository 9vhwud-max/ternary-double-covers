import Ternary.LittleowlSeparate

/-! At least four actual occurrences per colour for every connecting ordered pair. -/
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
def Plentiful (B : List (Box (d+2))) (q : Nat) (i j : Fin (d+2)) :=
  ∃ k, old i k=j ∧ ∀ v, q<(pairs B i k v).length

theorem arrow (p : Double B₂) (f : ChoiceRows B₂ F₂)
    {j₂ : Fin (d+2)} (h : Hard B₂ F₂ q w i₂ j₂) :
    Plentiful B₂ q i₂ j₂ := by
  obtain ⟨k,rfl⟩ := old_onto i₂ j₂ (Gumleaf.spoke f h).1
  exact ⟨k,rfl,count_pair p f h⟩

theorem linked (p : Double B₂) (f : ChoiceRows B₂ F₂)
    {g : Fin n → Fin (d+2)} (h : Malkoha.Links (fun i j => Wall B₂ F₂ U₀ (g i) (g j)))
    (a : U₀ q w) :
    Malkoha.Links (fun i j => Plentiful B₂ q (g i) (g j)) :=
  fun S y b => h S y fun i j t e => b i j t (arrow p f (e q w a))

theorem four_each (p : Double B₂) (t : B₂.length≤2^(d+2)) (f : ChoiceRows B₂ F₂) :
    ∃ J : List (Fin (d+2)), J.Nodup ∧ 8≤J.length ∧
      (∀ i, Woodswallow.Core B₂ 3 (J.get i)) ∧
      Malkoha.Links (fun i j => Plentiful B₂ 3 (J.get i) (J.get j)) := by
  obtain ⟨K,h,b,r,g,_⟩ := Tailorbird.witness p t f
  exact ⟨K,h.diff,b,g,linked p f r (all_pairs (dimension p t) (w:=1) (by decide))⟩

end Ternary.Littleowl
