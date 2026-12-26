import Ternary.SpoonbillSupport

/-! Every tournament is possible within radius four. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

open Quetzal

theorem safe_four (h : Tournament T) (i j k l : α) : Safe T (Four i j k l) := by
  intro a b c d e ha hb hc hd he g
  have nd : [a,b,c,d,e].Nodup := by
    simp [apart h g.first.ab, apart h g.first.bc, Ne.symm (apart h g.first.ca),
      apart h g.last.ab, apart h g.last.bc, Ne.symm (apart h g.last.ca), g.bd,g.be,g.cd,g.ce]
  have m (x : α) (p : Four i j k l x) : x ∈ [i,j,k,l] := by
    rcases p with (rfl|rfl|rfl)|rfl <;> simp
  have u := nd.length_le_of_subset (l₂ := [i,j,k,l]) (by
    intro x hx
    apply m x
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
  simp at u

theorem radius [Nonempty α] (D : Base α) (h : Tournament T) :
    Data (liftList D T) T := by
  refine ⟨⟨ends D T,even D T,?_⟩,contains_rows D T,h.diag⟩
  intro i j k l
  exact (calm_iff _ _).mp ((exact_support D h _).mpr (safe_four h i j k l))

theorem local_iff [Nonempty α] (D : Base α) (T : α → α → Bool) :
    (∃ L, Data L T) ↔ Tournament T := by
  constructor
  · rintro ⟨L,f⟩
    exact ⟨f.diag,fun n => f.skew n⟩
  · exact fun h => ⟨_,radius D h⟩

theorem all_bows [Nonempty α] (D : Base α) (h : Tournament T)
    (g : Bow T a b c d e) :
    let x := witness T a b c d e
    (∀ s, 4 ≤ (sectionAt (liftList D T) (x s)).length) ∧
    (∀ s i, Ink (x s) i ↔ Five a b c d e i) ∧
    x false a ≠ x true a ∧ (∀ i, i ≠ a → x false i = x true i) :=
  (radius D h).paired g

theorem safe_all (T : α → α → Bool) : Safe T (fun _ => True) ↔
    ∀ a b c d e, ¬ Bow T a b c d e :=
  ⟨fun h _ _ _ _ _ => h trivial trivial trivial trivial trivial,
    fun h a b c d e _ _ _ _ _ => h a b c d e⟩

end Ternary.Spoonbill
