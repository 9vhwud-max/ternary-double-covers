import Ternary.RazorbillAccept

/-! The unique-solution criterion and the even all-pair construction. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

noncomputable def keep (D : Base α) (T : α → α → Bool) (J : Mask α) :=
  parity D.bits (accept D T J)

variable (D : Base α) (T : α → α → Bool)

theorem translated_pass {J z : Mask α} (g : accept D T J z = true) (u : Mask α) :
    accept D T J (plusMask z u) = accept D T J u := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_, accept_plus D T g⟩
  simpa only [plus_twice] using accept_plus D T g h

theorem keep_iff (J : Mask α) :
    keep D T J = true ↔ ∀ z, accept D T J z = true → z = empty α := by
  constructor
  · intro e z pass
    funext i
    cases v : z i
    · rfl
    · have a := pair_out D.simple (plusMask z) (fun x => x i) (accept D T J)
        (fun _ _ => D.complete _) (plus_twice z)
        (fun x => by simp [plusMask,v]) (translated_pass D T pass)
      unfold keep at e
      rw [e] at a; contradiction
  · intro g
    exact parity_single D.simple (D.complete (empty α)) _ (fun x =>
      ⟨g x,fun p => by rw [p]; exact accept_empty _ _ _⟩)

noncomputable def liftList : List (Tile α) :=
  endpt true :: (D.bits.filter (keep D T)).map (tileAt D T)

theorem tally_parity (x : Tile α) :
    parity D.bits (fun J => keep D T J && decide (Meets (tileAt D T J) x)) =
      decide (Meets (endpt true) x) := by
  have e := one_term D T x
  rw [Base.regroup] at e
  refine Eq.trans ?_ e
  apply parity_congr
  intro J _
  simp only [test,parity_and,keep]
  rw [Bool.and_comm]

/-- An exact even omission list for every Boolean table. -/
theorem even : EvenGrid (liftList D T) := by
  intro x
  unfold sectionAt
  rw [parity_card]
  unfold liftList
  rw [parity,parity_map,parity_filter,tally_parity]
  simp

theorem tile_none (J : Mask α) (i : α) :
    tileAt D T J i = none ↔ J i = true := by
  cases e : J i <;> simp [tileAt,e]

theorem injective (J K : Mask α) (h : tileAt D T J = tileAt D T K) : J = K := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [← tile_none D T,← tile_none D T,h]

theorem tile_empty : tileAt D T (empty α) = endpt false := by
  funext i
  unfold tileAt
  rw [flow_zero]; rfl

theorem keep_empty : keep D T (empty α) = true := by
  rw [keep_iff]
  intro z pass
  obtain ⟨sub,_⟩ := (accept_iff _ _ _ _).mp pass
  funext i
  cases h : z i
  · rfl
  · exact (sub i h).symm

theorem ends (b : Bool) : endpt b ∈ liftList D T := by
  cases b
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨empty α,
      List.mem_filter.mpr ⟨D.complete _,keep_empty _ _⟩,tile_empty D T⟩)
  · exact .head _

end Ternary.Razorbill
