import Ternary.BluefinchExclude

/-! Allow different mixtures of products and individual rows in each bill. -/
namespace Ternary.Whistler
open Lower Chart
set_option maxHeartbeats 3680000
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
/-- A single linear payment to erase P. -/
def Bought (b c s : Nat) (P : Window d → Prop) :=
  ∃ (Q : List (Box d)) (Z : List (Window d)),
    b*Q.length+c*Z.length≤s ∧ ∀ x, P x → Active.count Q x=0 → x∈Z

theorem raise (p : Bought b c s P) (h : ∀ x, S x → P x) (v : s≤t) :
    Bought b c t S := by
  obtain ⟨Q,Z,e,g⟩ := p
  exact ⟨Q,Z,by omega,fun x a => g x (h x a)⟩

theorem lower (h : ¬Bought b c s P) (u : b*q+c*w≤s) :
    ¬Erasable P q w := by
  rintro ⟨Q,Z,f,g,l⟩
  have := Nat.mul_le_mul_left b f
  have := Nat.mul_le_mul_left c g
  exact h ⟨Q,Z,by omega,l⟩

theorem gather (K : List (Fin d)) (h : ∀ i∈K, Bought b c s (F i)) :
    Bought b c (K.length*s) (fun x => ∃ i∈K, F i x) := by
  induction K with
  | nil => exact ⟨[],[],by simp⟩
  | cons i K ih =>
    obtain ⟨B,Y,e,g⟩ := h i List.mem_cons_self
    obtain ⟨Q,Z,t,l⟩ := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    refine ⟨B++Q,Y++Z,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.succ_mul,Nat.mul_add]
      omega
    rintro x ⟨j,m,p⟩ y
    rw [Stilts.append] at y
    rcases List.mem_cons.mp m with rfl|a
    · exact List.mem_append.mpr (.inl (g _ p (by omega)))
    exact List.mem_append.mpr (.inr (l _ ⟨j,a,p⟩ (by omega)))

end Ternary.Whistler
