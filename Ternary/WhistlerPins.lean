import Ternary.WhistlerJoined

/-! Combine the separately pinned bills at their discounted fees. -/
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
theorem gather_pins (K : List (Fin d)) (h : ∀ i∈K, Bought b c s (F i))
    (u : ∀ i x, F i x → i∉J ∧ axis x i=none) :
    ∃ (q : Nat) (W : List (Window d)), b*q+c*W.length≤K.length*s ∧
      Guard J (fun x => (∃ i∈K, F i x) ∧ x∉W) q := by
  induction K with
  | nil =>
    refine ⟨0,[],by simp,empty ?_⟩
    simp
  | cons i K ih =>
    obtain ⟨B,Y,e,g⟩ := h i List.mem_cons_self
    obtain ⟨q,Z,t,l⟩ := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    by_cases a : ∃ x, F i x
    · obtain ⟨x,f⟩ := a
      refine ⟨B.length+q,Y++Z,?_,?_⟩
      · simp only [List.length_append,List.length_cons,Nat.succ_mul,Nat.mul_add];omega
      have p : Guard J (fun x => F i x ∧ x∉Y) B.length := by
        refine .pinned i (u i x f).1 B ?_
        rintro x ⟨j,v⟩
        exact ⟨(u i _ j).2,Nat.pos_of_ne_zero (fun z => v (g _ j z))⟩
      refine .join p l ?_
      rintro x ⟨⟨j,m,v⟩,z⟩
      rcases List.mem_cons.mp m with rfl|r
      · exact .inl ⟨v,fun y => z (List.mem_append.mpr (.inl y))⟩
      exact .inr ⟨⟨j,r,v⟩,fun y => z (List.mem_append.mpr (.inr y))⟩
    refine ⟨q+0,Z,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_zero];omega
    refine .join l (P:=fun x => (∃ j∈i::K, F j x) ∧ x∉Z)
      (empty (P:=fun _ => False) (by simp)) ?_
    rintro x ⟨⟨j,m,v⟩,z⟩
    rcases List.mem_cons.mp m with rfl|r
    · exact False.elim (a ⟨_,v⟩)
    exact .inl ⟨⟨j,r,v⟩,z⟩

end Ternary.Whistler
