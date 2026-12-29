import Ternary.HelmetbillPair

/-! Add two overlapping trades and subtract the shared reference colour. -/
namespace Ternary.Thickknee
open Lower Chart
set_option maxHeartbeats 5250000
set_option maxRecDepth 5256

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot
open Flyrobin
open Pettybird
open Mountainwren
open Helmetbill
variable {u : Fin 3} {A B : Tail i → Prop}

def Region (L : List (Item d)) (i : Fin d) (v w : Fin 3) (A : Tail i → Prop) :=
  ∀ c ∈ rows L i, ∀ q ∈ rows L i, A c → Edge L i v w c q → A q

noncomputable def dual (v w u : Fin 3) (A B : Tail i → Prop) (c : Tail i) :=
  if B c then u else if A c then w else v

theorem nested (h : Covers L) (ha : Region L i v w A) (hb : Region L i w u B)
    (hn : ∀ c ∈ rows L i, B c → A c) :
    Selects L i (dual v w u A B) := by
  intro p
  let F := fun (s : Tail i → Fin 3) (c : Tail i) => tone L i (s c) c * (hit c p : Int)
  let a := F (fun c => if A c then w else v)
  let b := F (fun c => if B c then u else w)
  let f := F (dual v w u A B)
  let g := F (fun _ => w)
  have sa : zsum (rows L i) a = 2 := trade h A ha p
  have sb : zsum (rows L i) b = 2 := trade h B hb p
  have sg : zsum (rows L i) g = 2 := exact_tone h i w p
  have hs (c : Tail i) (hc : c ∈ rows L i) : f c + g c = a c + b c := by
    by_cases ht : B c
    · simp only [f,g,a,b,F,dual,ite_eq_left ht,ite_eq_left (hn c hc ht)]
      omega
    simp only [f,g,a,b,F,dual,ite_eq_right ht]
  have he : zsum (rows L i) (fun c => f c + g c) =
      zsum (rows L i) (fun c => a c + b c) := by
    apply Int.le_antisymm
    · exact zsum_le fun c hc => Int.le_of_eq (hs c hc)
    exact zsum_le fun c hc => Int.le_of_eq (hs c hc).symm
  rw [zsum_plus,zsum_plus,sa,sb,sg] at he
  change zsum (rows L i) f = 2
  omega

end Ternary.Thickknee
