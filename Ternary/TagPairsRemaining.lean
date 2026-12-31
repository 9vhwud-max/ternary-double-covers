import Ternary.TagPairsThin

/-! A missing cell leaves two slots outside its row and column. -/
namespace Ternary.TagPairs
open Cycle Lift
set_option maxHeartbeats 7990000
set_option maxRecDepth 7996

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
theorem remaining {t u v w : Six} (n : [t,u,v,w].Nodup) :
    ∃ p q, p≠q ∧ ∀ s : Six, (s≠t ∧ s≠u ∧ s≠v ∧ s≠w) ↔ s=p ∨ s=q := by
  obtain ⟨p,a,b,c,e,_⟩ := TagGap.spare t u v w w
  obtain ⟨q,r,y,k,m,z⟩ := TagGap.spare t u v w p
  have d1 : [t,u,v,w,p,q].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at n ⊢
    grind
  refine ⟨p,q,Ne.symm z,?_⟩
  intro s
  have := TagGap.exhaust d1 s
  grind

theorem other_two {W : Atlas d} (h : Balanced W) {i j : Fin d} {a b : Hue}
    (z : ¬occ W i j a b) :
    ∃ p q, p≠q ∧ ∀ s, (W s i≠a ∧ W s j≠b) ↔ s=p ∨ s=q := by
  obtain ⟨t,u,m,c⟩ := pair_only (h i) a
  obtain ⟨v,w,n,e⟩ := pair_only (h j) b
  have r (s : Six) : ¬((s=t ∨ s=u) ∧ (s=v ∨ s=w)) :=
    fun o => z ⟨s,(c s).mpr o.1,(e s).mpr o.2⟩
  have g : [t,u,v,w].Nodup := by
    have := r t
    have := r u
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  obtain ⟨p,q,d1,d2⟩ := remaining g
  refine ⟨p,q,d1,?_⟩
  intro s
  rw [←d2 s]
  have a1 := c s
  have a2 := e s
  grind

end Ternary.TagPairs
