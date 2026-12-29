import Ternary.LongspurResolve

/-! The sum of the four restriction costs is at most twice the original cost. -/
namespace Ternary.Longspur
open Lower Chart
set_option maxHeartbeats 3660000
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
theorem divide (h : Guard (J.map (old j)) R q) : Splits j J R q := by
  induction h with
  | whole D h =>
    refine ⟨fun u => 2*(takeCut D j u).length,?_,?_⟩
    · have := Hawkfinch.balance D j
      simp only [Greylag.four] at this ⊢
      omega
    intro u
    refine .whole (takeCut D j u) ?_
    intro x z
    rw [←count_cut]
    exact h _ z
  | pinned i e D h =>
    by_cases f : i=j
    · subst i;exact resolve D h
    obtain ⟨k,rfl⟩ := old_onto j i f
    exact cut_pin (fun m => e (List.mem_map.mpr ⟨k,m,rfl⟩)) D h
  | join _ _ z a b =>
    obtain ⟨l,f,g⟩ := a
    obtain ⟨r,t,s⟩ := b
    refine ⟨fun u => l u+r u,?_,fun u => .join (g u) (s u) (fun _ => z _)⟩
    simp only [Greylag.four] at f t ⊢
    omega

end Ternary.Longspur
