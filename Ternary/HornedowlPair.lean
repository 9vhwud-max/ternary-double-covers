import Ternary.GreylarkLimits

/-! Completing any two exceptional rows with a single deleting box. -/
namespace Ternary.Hornedowl
open Lower Chart
set_option maxHeartbeats 3530000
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
/-- One box can mark an arbitrary pair of windows, even if they coincide. -/
theorem pair (x y : Window d) : ∃ b : Box d, vol x b=1 ∧ vol y b=1 := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ d ih =>
    let f := fun i : Fin 6 => if i.val<3 then Side.one ⟨i.val%3,by omega⟩
         else Side.omitOne ⟨i.val%3,by omega⟩
    have h : ∀ u v : Cut, ∃ i : Fin 6, overlap u (f i)=1 ∧ overlap v (f i)=1 := by
      unfold f
      intro u v
      cases u <;> cases v <;> decide +revert
    obtain ⟨i,a,b⟩ := h x.1 y.1
    obtain ⟨t,c,e⟩ := ih x.2 y.2
    exact ⟨(f i,t),by simp [vol,a,c],by simp [vol,b,e]⟩

theorem mark {b : Box d} (a : vol x b=1) (Q : List (Box d)) :
    0<Active.count (b::Q) x := by
  rw [←unitCount]
  simp [units,a]

theorem pay_rows (W : List (Window d)) :
    ∃ Q : List (Box d), 2*Q.length≤W.length+1 ∧ Q.length≤W.length ∧
      ∀ x∈W, 0<Active.count Q x := by
  match W with
  | [] => exact ⟨[],by simp,by simp,by simp⟩
  | [x] =>
    obtain ⟨b,a,_⟩ := pair x x
    refine ⟨[b],by simp,by simp,?_⟩
    intro y m
    obtain rfl := List.mem_singleton.mp m
    exact mark a _
  | x::y::W =>
    obtain ⟨Q,e,l,g⟩ := pay_rows W
    obtain ⟨b,p,t⟩ := pair x y
    refine ⟨b::Q,by simp only [List.length_cons];omega,by simp only [List.length_cons];omega,?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact mark p _
    rcases List.mem_cons.mp m with rfl|m
    · exact mark t _
    have f := g z m
    have u := Stilts.append [b] Q z
    simp only [List.singleton_append] at u
    omega

end Ternary.Hornedowl
