import Ternary.TagExteriorOpposite

/-! Choosing a representative for each of four alternative pairs. -/
namespace Ternary.TagGap
open Cycle Lift
set_option maxHeartbeats 7800000
set_option maxRecDepth 7806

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
open TagBlock (Link)
open TagExterior (Square value plane)

theorem spare (t a b c e : Six) :
    ∃ v : Six, v≠t ∧ v≠a ∧ v≠b ∧ v≠c ∧ v≠e := by
  apply Classical.byContradiction
  intro h
  have q : List.finRange 6 ⊆ [t,a,b,c,e] := by
    intro v _
    simp only [List.mem_cons,List.not_mem_nil]
    apply Classical.byContradiction
    intro m
    apply h
    exact ⟨v,fun p => m (.inl p),fun p => m (.inr (.inl p)),
      fun p => m (.inr (.inr (.inl p))),fun p => m (.inr (.inr (.inr (.inl p)))),
      fun p => m (.inr (.inr (.inr (.inr (.inl p)))))⟩
  have n := (List.nodup_finRange 6).length_le_of_subset q
  rw [List.length_finRange] at n
  change 6≤5 at n
  omega

theorem exhaust {t a b c e v : Six}
    (n : [t,a,b,c,e,v].Nodup) (s : Six) :
    s=t ∨ s=a ∨ s=b ∨ s=c ∨ s=e ∨ s=v := by
  apply Classical.byContradiction
  intro h
  have q : [s,t,a,b,c,e,v].Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp only [List.mem_cons,List.not_mem_nil];grind,n⟩
  have w : [s,t,a,b,c,e,v] ⊆ List.finRange 6 := fun _ _ => List.mem_finRange _
  have k := q.length_le_of_subset w
  rw [List.length_finRange] at k
  exact (by decide : ¬7≤6) k

/-- Away from v the four alternative cells have no repeats. -/
theorem omit_one {W : Atlas d} {t : Six} {i j : Fin d}
    (h : Square W t i j) :
    ∃ v, v≠t ∧ (∀ x y, x≠t → y≠t → x≠v → y≠v →
      W x i=W y i → W x j=W y j → x=y) ∧
      ∀ a b, a≠W t i → b≠W t j → ∃ u, u≠v ∧ W u i=a ∧ W u j=b := by
  let a := alt (W t i) false
  let b := alt (W t i) true
  let c := alt (W t j) false
  let e := alt (W t j) true
  have A : a≠W t i := away _ _
  have B : b≠W t i := away _ _
  have C : c≠W t j := away _ _
  have E : e≠W t j := away _ _
  have d1 : a≠b := fun z => Bool.false_ne_true (alt_inj _ _ _ z)
  have d2 : c≠e := fun z => Bool.false_ne_true (alt_inj _ _ _ z)
  obtain ⟨p,p1,p2⟩ := h _ _ A C
  obtain ⟨q,q1,q2⟩ := h _ _ A E
  obtain ⟨r,r1,r2⟩ := h _ _ B C
  obtain ⟨s,s1,s2⟩ := h _ _ B E
  obtain ⟨v,v1,v2,v3,v4,v5⟩ := spare t p q r s
  have n : [t,p,q,r,s,v].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  refine ⟨v,v1,?_,?_⟩
  · intro x y
    have m1 := exhaust n x
    have m2 := exhaust n y
    grind
  intro l m l1 m1
  rcases alternatives _ _ l1 with l2|l2 <;> rcases alternatives _ _ m1 with m2|m2
  · exact ⟨p,Ne.symm v2,p1.trans l2.symm,p2.trans m2.symm⟩
  · exact ⟨q,Ne.symm v3,q1.trans l2.symm,q2.trans m2.symm⟩
  · exact ⟨r,Ne.symm v4,r1.trans l2.symm,r2.trans m2.symm⟩
  exact ⟨s,Ne.symm v5,s1.trans l2.symm,s2.trans m2.symm⟩

end Ternary.TagGap
