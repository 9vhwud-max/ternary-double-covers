import Ternary.BowerbirdLetters

/-! In every position the three physical prices and the star price sum to twice the cost. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

theorem conserve (h : Regular G) :
    sidePrice G 0+wallet (sectionAt G 0)+wallet (sectionAt G 1)+wallet (sectionAt G 2)=
      2*wallet G := by
  obtain ⟨s,_⟩ := actual h.physical h.solid h.panel
  have := tariffs G bit []
  simp only [silent s,Greylag.four,actual_cost h,read_letter h,star_total h] at this
  simpa [crop,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this

theorem lower_step {w : Nat} (h : Regular G)
    (k : ∀ H : List (List (Box d)), Regular H → w≤wallet H) (i : Fin (d+1)) :
    sidePrice G i+3*w≤2*wallet G := by
  let R := forceAt (Bustard.identity (d+1)) 0 i
  have e : R.read 0=i := placed _ _ _
  have z := ordered h R
  have q := conserve z
  rw [same_wallet,shift_total,e] at q
  have v (a : Fin 3) := k _ (letter z a)
  have := v 0;have := v 1;have := v 2
  omega

theorem through (n : d≤5) (h : Regular V) : 2^d≤wallet V := by
  have l := Raven.through_five n h.physical h.solid h.panel
  rw [List.length_nil] at l
  have := spent V;omega

theorem six_star {G : List (List (Box 6))} (h : Regular G) (z : wallet G<64)
    (i : Fin 6) : sidePrice G i≤30 := by
  have k := lower_step h (fun _ x => through (by decide) x) i
  omega

end Ternary.Bowerbird
