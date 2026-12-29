import Ternary.LittleowlParity

/-! The cost of parity agreement and forward-reverse separation on the same strict witnesses. -/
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
/-- Even a list required to agree only on the arrow witnesses
must pay for the full anti-erasure budget. -/
theorem unavoidable {i' : Fin d} (h : Hard A F q w i i') (z : W.length≤w)
    (g : ∀ x, Fan A F i i' x → x∉W → Active.count Q x%2=1) : q<Q.length := by
  apply Nat.lt_of_not_ge
  intro u
  obtain ⟨x,f,a,b⟩ := survivor h u z
  have := g x f b
  omega

theorem count_pair (p : Double B₂) (f : ChoiceRows B₂ F₂)
    (h : Hard B₂ F₂ q w i₂ (old i₂ j₁)) (v : Fin 3) :
    q<(pairs B₂ i₂ j₁ v).length := by
  rw [←population]
  exact unavoidable h (W:=[]) (Nat.zero_le _) (fun _ y _ => odd p f y v)

theorem separated (p : Double B₂) (f : ChoiceRows B₂ F₂)
    (h : Hard B₂ F₂ q w i₂ (old i₂ j₁))
    {i' : Fin (d+2)} {j' : Fin (d+1)} (u : i'=old i₂ j₁) (z : old i' j'=i₂)
    (v r : Fin 3) (P : List (Box (d+2))) (W : List (Window (d+2))) (b : W.length≤w)
    (g : ∀ x, axis x i₂=none → axis x i'=none → x∉W →
      Active.count P x%2=(Active.count (lifted B₂ i₂ j₁ v) x+
        Active.count (lifted B₂ i' j' r) x)%2) : q<P.length := by
  apply unavoidable h b
  intro x y a
  have t : Fan B₂ F₂ (old i' j') i' x := by rw [z,u];exact y
  rw [g x (f.valid _ _ y.1).1 t.2.1 a]
  have := odd p f y v
  have := even p f t r
  omega

end Ternary.Littleowl
