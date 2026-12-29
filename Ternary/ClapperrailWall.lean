import Ternary.ClapperrailRegion

/-! No small source even after all affordable strict arrows have been removed. -/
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
theorem enters (p : Double A) (f : ChoiceRows A F) (a : U₀ 0 0)
    (h : J.Nodup) (l : 1≤J.length) (v : J.length≤8) (z : J.length<d)
    (y : Fits d J.length A.length c U₀) :
    ∃ i, i∉J ∧ ∃ j∈J, Wall A F U₀ i j := by
  obtain ⟨t,g,b⟩ := price_max a l z y
  obtain ⟨i,n,_,_,j,u,m⟩ := Whistler.paired p f h l v (Nat.le_refl _) g
  exact ⟨i,n,j,u,fun q w s => Whistler.lower m (b q w s)⟩

def Passes (d s m : Nat) (U₀ : Nat → Nat → Prop) :=
  ∀ r, 1≤r → r≤s → ∃ c, Fits d r m c U₀

theorem source_bound (p : Double A) (f : ChoiceRows A F) (a : U₀ 0 0)
    (v : s≤8) (z : s<d) (y : Passes d s A.length U₀) (h : Source (Wall A F U₀) J) :
    s<J.length := by
  apply Nat.lt_of_not_ge
  intro b
  obtain ⟨_,u⟩ := y _ h.used b
  obtain ⟨i,n,j,m,r⟩ := enters p f a h.diff h.used (by omega) (by omega) u
  exact n (h.shut _ m i r)

theorem source_block (p : Double A) (f : ChoiceRows A F) (a : U₀ 0 0)
    (v : s≤8) (z : s<d) (y : Passes d s A.length U₀) :
    ∃ J, Source (Wall A F U₀) J ∧ s<J.length ∧
      Malkoha.Links (fun i j => Wall A F U₀ (J.get i) (J.get j)) := by
  obtain ⟨J,h,_,b⟩ := component (initial (Wall A F U₀) (by omega))
  exact ⟨J,h,source_bound p f a v z y h,b⟩

end Ternary.Clapperrail
