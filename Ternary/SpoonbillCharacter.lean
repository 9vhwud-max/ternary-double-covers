import Ternary.SpoonbillRadius

/-! Simultaneous realization and uniqueness of light projections. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

open Quetzal

variable {L R : List (Tile α)} {P : α → Prop}

theorem realize_iff [Nonempty α] (D : Base α) (T : α → α → Bool) :
    (∃ L, Realizes L T ∧ Light L) ↔ Tournament T ∧ ∀ a b c d e, ¬ Bow T a b c d e := by
  constructor
  · rintro ⟨L,f,p⟩
    have r := f.rows p
    exact ⟨⟨f.diag,fun n => r.skew n⟩,fun _ _ _ _ _ => r.no_bow⟩
  · rintro ⟨h,s⟩
    refine ⟨_,standard D h,?_⟩
    intro x
    exact (exact_support D h _).mpr ((safe_all _).mpr s) x (fun _ _ => trivial)

theorem deck_axes (D : Base α) (P : α → Prop) :
    ∃ I : List (Inside P), ∀ i, i ∈ I := by
  let H := D.axes.filter fun i => decide (P i)
  let f (i : {a // a ∈ H}) : Inside P := ⟨i.val,of_decide_eq_true
    (List.mem_filter.mp i.property).2⟩
  refine ⟨H.attach.map f,?_⟩
  intro i
  have v : i.val ∈ H := List.mem_filter.mpr ⟨D.full _,decide_eq_true i.property⟩
  exact List.mem_map.mpr ⟨⟨i.val,v⟩,List.mem_attach _ _,Subtype.ext rfl⟩

theorem Realizes.unique [Nonempty α] (f : Realizes L T) (g : Realizes R T)
    (u : Light L) (v : Light R) (I : List α) (all : ∀ i, i ∈ I) : L.Perm R := by
  apply (List.perm_ext_iff_of_nodup (u.simple f.ends) (v.simple g.ends)).mpr
  intro w
  exact ((f.rows u).normal I all).trans ((g.rows v).normal I all).symm

theorem Realizes.unique_on [Nonempty α] (f : Realizes L T) (D : Base α)
    (h : Tournament T) (p : Calm L P) (ne : ∃ i, P i) :
    (deck P L).Perm (deck P (liftList D T)) := by
  obtain ⟨i,hi⟩ := ne
  letI : Nonempty (Inside P) := ⟨⟨i,hi⟩⟩
  obtain ⟨I,all⟩ := deck_axes D P
  exact (f.project P).unique ((standard D h).project P) ((calm_iff _ _).mp p)
    ((calm_iff _ _).mp (f.minimal D h p)) I all

/-- A single realization attains all possible caps at once. -/
theorem simultaneous [Nonempty α] (D : Base α) (h : Tournament T) :
    Data (liftList D T) T ∧
      (∀ P, Light (deck P (liftList D T)) ↔ Safe T P) ∧
      ∀ R, Realizes R T → ∀ P, Light (deck P R) → (∃ i, P i) →
        (deck P R).Perm (deck P (liftList D T)) := by
  exact ⟨radius D h, fun P => (calm_iff _ _).symm.trans (exact_support D h P),
    fun _ f _ p => f.unique_on D h ((calm_iff _ _).mpr p)⟩

end Ternary.Spoonbill
