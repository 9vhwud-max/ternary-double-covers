import Ternary.ClapperrailWall

/-! Every large linked set has genuine unpatchable pressure columns and singleton sides. -/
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
open Parrotbill Woodswallow
variable {G : Fin n → Fin n → Prop}

theorem other (a : 2≤n) (i : Fin n) : ∃ j : Fin n, j≠i := by
  by_cases h : i.val=0
  · exact ⟨⟨1,by omega⟩,fun e => by have : 1=i.val := congrArg Fin.val e;omega⟩
  exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩

theorem incident (v : Malkoha.Links G) (a : 2≤n) (i : Fin n) :
    (∃ j, G i j) ∧ ∃ j, G j i := by
  obtain ⟨k,h⟩ := other a i
  constructor
  · apply Classical.byContradiction
    intro m
    apply h
    exact v (fun j => j=i) ⟨i,rfl⟩
      (fun _ j e g => False.elim (m ⟨j,e ▸ g⟩)) k
  apply Classical.byContradiction
  intro m
  have y := v (fun j => j≠i) ⟨k,h⟩
    (fun j _ _ g e => m ⟨j,e ▸ g⟩) i
  exact y rfl

theorem inside (p : Double A) (f : ChoiceRows A F) (a : U₀ 0 0)
    (u : U₀ q 0) {g : Fin n → Fin d} (v : 2≤n)
    (r : Malkoha.Links (fun i j => Wall A F U₀ (g i) (g j))) (i : Fin n) :
    Woodswallow.Core A q (g i) := by
  obtain ⟨⟨j,h⟩,⟨k,b⟩⟩ := incident r v i
  refine ⟨joint_solo (to_joint (of_double p).balanced (Gumleaf.spoke f (b 0 0 a))),?_⟩
  rintro ⟨Q,e,w⟩
  apply h _ _ u
  refine ⟨Q,[],e,Nat.le_refl _,?_⟩
  intro x z y
  have := w x (f.valid _ _ z.1)
  omega

theorem inherited (f : ChoiceRows A F) (a : U₀ 0 0) {g : Fin n → Fin d}
    (r : Malkoha.Links (fun i j => Wall A F U₀ (g i) (g j))) :
    Malkoha.Strong A g :=
  fun S y h => r S y fun i j e v => h i j e (Gumleaf.spoke f (v 0 0 a))

theorem core_bound (p : Double A) (f : ChoiceRows A F) (a : U₀ 0 0)
    (u : U₀ q 0) (l : 1≤s) (v : s≤8) (z : s<d) (y : Passes d s A.length U₀) :
    ¬Malkoha.Width A (Woodswallow.Core A q) s := by
  intro m
  obtain ⟨K,b,e,r⟩ := source_block p f a v z y
  exact Nat.not_le_of_gt e (m _ b.used K.get (Malkoha.indices b.diff)
    (inside p f a u (g:=K.get) (by omega) r) (inherited f a r))

end Ternary.Clapperrail
