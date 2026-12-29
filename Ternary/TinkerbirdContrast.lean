import Ternary.TreepieCommon

/-! Distinct parity traces agreeing on nonpoints branch in two letters. -/
namespace Ternary.Tinkerbird
open Lower Chart
set_option maxHeartbeats 3240000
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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
def bit (B : List (Box d)) (w : Window d) := Active.count B w%2

/-- Two binary mark patterns agree on all nonpoints but are not identical on this slice. -/
structure Contrast (A B : List (Box d)) (X : Path (Fin d)) : Prop where
  clear : ∀ x, Along X x → External X x → bit A x=bit B x
  used : ∃ x, Along X x ∧ bit A x≠bit B x

theorem swap {x : Window d} {Z : Path (Fin (d+1))} (f : Free Z j)
    (s : Along Z (extendAt x j u)) (v : Cut) :
    Along ((j,v)::Z) (extendAt x j v) := by
  rintro ⟨i,w⟩ h
  rcases List.mem_cons.mp h with b|b
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
    exact at_new _ _ _
  have e : i≠j := fun a => f (List.mem_map.mpr ⟨(i,w),b,a⟩)
  have z : axis (extendAt x j u) i=w := s _ b
  change axis (extendAt x j v) i=w
  obtain ⟨k,m⟩ := old_onto j i e
  rw [←m,old_window] at z ⊢
  exact z

theorem two (L V : List (Box (d+1))) (j : Fin (d+1)) (x : Window d) (u : Cut)
    (h : bit L (extendAt x j none)=bit V (extendAt x j none))
    (k : bit L (extendAt x j u)≠bit V (extendAt x j u)) :
    ∃ a b : Fin 3, a≠b ∧ bit L (extendAt x j (some a))≠bit V (extendAt x j (some a)) ∧
      bit L (extendAt x j (some b))≠bit V (extendAt x j (some b)) := by
  have t := fan L j x
  have r := fan V j x
  let p := fun a => bit L (extendAt x j (some a))=bit V (extendAt x j (some a))
  have w : (¬p 0 ∧ ¬p 1) ∨ (¬p 0 ∧ ¬p 2) ∨ (¬p 1 ∧ ¬p 2) := by
    simp only [p,bit,Greylag.four] at *
    rcases choices u with z|z|z|z <;> rw [z] at k <;> omega
  rcases w with b|b|b
  · exact ⟨0,1,by decide,b⟩
  · exact ⟨0,2,by decide,b⟩
  exact ⟨1,2,by decide,b⟩

end Ternary.Tinkerbird
