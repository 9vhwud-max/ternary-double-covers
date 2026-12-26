import Ternary.QuetzalBank

/-! Ten simultaneous heavy windows for a regular five-cycle configuration. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- A regular five-vertex subtournament in cyclic order. -/
structure Ring (T : α → α → Bool) (a b c d e : α) : Prop where
  ab : T a b = true
  bc : T b c = true
  cd : T c d = true
  de : T d e = true
  ea : T e a = true
  ac : T a c = true
  bd : T b d = true
  ce : T c e = true
  da : T d a = true
  eb : T e b = true

theorem Ring.turn (g : Ring T a b c d e) : Ring T b c d e a :=
  ⟨g.bc,g.cd,g.de,g.ea,g.ab,g.bd,g.ce,g.da,g.eb,g.ac⟩

def Ring.site (g : Ring T a b c d e) (h : Data L T) : Crossing T :=
  ⟨a,b,d,c,e, ⟨⟨g.ab,g.bd,g.da⟩,⟨g.ac,g.ce,g.ea⟩,
    h.diff g.bc,Ne.symm (h.diff g.eb),Ne.symm (h.diff g.cd),h.diff g.de⟩⟩

theorem by_centre (A : List (Crossing T)) (u : (A.map Crossing.a).Nodup) :
    (A.map Crossing.key).Nodup := by
  induction A with
  | nil => simp
  | cons x A ih =>
    rw [List.map_cons,List.nodup_cons] at u ⊢
    refine ⟨?_,ih u.2⟩
    intro m
    obtain ⟨y,hy,e⟩ := List.mem_map.mp m
    exact u.1 (List.mem_map.mpr ⟨y,hy,congrArg Prod.snd e⟩)

def orbit (h : Data L T) (g : Ring T a b c d e) : List (Crossing T) :=
  [g.site h,g.turn.site h,g.turn.turn.site h,g.turn.turn.turn.site h,
    g.turn.turn.turn.turn.site h]

theorem Data.ten (h : Data L T) (g : Ring T a b c d e) :
    let P := bank (orbit h g)
    P.Nodup ∧ P.length = 10 ∧ ∀ p ∈ P, 4 ≤ (sectionAt L p).length := by
  have n : ((orbit h g).map Crossing.a).Nodup := by
    change [a,b,c,d,e].Nodup
    simp [h.diff g.ab,h.diff g.bc,h.diff g.cd,h.diff g.de,Ne.symm (h.diff g.ea),
      h.diff g.ac,h.diff g.bd,h.diff g.ce,Ne.symm (h.diff g.da),Ne.symm (h.diff g.eb)]
  exact h.budget _ (by_centre _ n)

end Ternary.Quetzal
