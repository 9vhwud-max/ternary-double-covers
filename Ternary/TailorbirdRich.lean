import Ternary.TailorbirdStrict

/-! Eight vertices in the rich three-colour graph; nine on the one-patch core at ten. -/
namespace Ternary.Tailorbird
open Lower Chart
set_option maxHeartbeats 3710000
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
open Parrotbill Woodswallow
theorem witness (p : Double A) (t : A.length≤2^d) (f : ChoiceRows A F) :
    ∃ J, Source (Wall A F (Paired d)) J ∧ 8≤J.length ∧
      Malkoha.Links (fun i j => Wall A F (Paired d) (J.get i) (J.get j)) ∧
      (∀ i, Woodswallow.Core A 3 (J.get i)) ∧ (∀ i, Rich A (J.get i)) ∧
      Malkoha.Strong A J.get ∧ Malkoha.Links (fun i j => Joint A (J.get i) (J.get j)) := by
  have y := dimension p t
  have a : Paired d 0 0 := all_pairs y (by decide)
  obtain ⟨J,b,e,r⟩ := source_block p f a (by decide) (by omega) (paired_pass y t)
  have z := inside p f a (all_pairs y (q:=3) (by decide)) (g:=J.get) (by omega) r
  have g := inherited f a r
  have v := (of_double p).balanced
  refine ⟨J,b,e,r,z,fun i => Woodswallow.rich v (z i),g,?_⟩
  exact fun S u m => g S u fun i j x h => m i j x (to_joint v h)

abbrev Ten (q w : Nat) := 4*q+w≤4

theorem ten_pass (t : m≤1024) : Passes 10 8 m Ten := by
  intro r u b
  by_cases z : r≤7
  · obtain ⟨c,y⟩ := paired_pass (by decide : 10≤10) t r u z
    exact ⟨c,fun q w g => y q w (all_pairs (by decide) (by unfold Ten at g;omega))⟩
  rw [show r=8 by omega]
  refine ⟨1,?_⟩
  intro q w g
  right
  refine ⟨rfl,?_⟩
  change 4*m+2*(8*(4*q+1*w))<4173
  unfold Ten at g
  omega

theorem tenth {B : List (Box 10)} (p : Double B) (t : B.length≤1024) :
    ¬Malkoha.Width B (Woodswallow.Core B 1) 8 :=
  core_bound p (Gumleaf.full p) (by decide : Ten 0 0)
    (by decide : Ten 1 0) (by decide) (by decide) (by decide) (ten_pass t)

end Ternary.Tailorbird
