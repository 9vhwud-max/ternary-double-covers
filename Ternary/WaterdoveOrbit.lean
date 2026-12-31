import Ternary.CloudlarkLower

/-! Multiplicity one on every member of a binary partition. -/
namespace Ternary.Waterdove
open Cycle Lift
set_option maxHeartbeats 6720000
set_option maxRecDepth 6726

open Rustywing Amberwing Gliderwing
variable {d : Nat} {a : Hue}

theorem above (s t : Side) (x : Tile) (L : List (Box d)) :
    (rows (front s L)).count (t::x) =
      if s=t then (rows L).count x else 0 := by
  induction L with
  | nil => split <;> rfl
  | cons b L ih =>
    change ((s::unpack b)::rows (front s L)).count (t::x) =
      if s=t then (unpack b::rows L).count x else 0
    by_cases v : s=t
    · subst t
      by_cases w : unpack b=x <;> simp [w,ih]
    · simp [ih,v]

def Uniform (a : Hue) (d : Nat) (b : Tile) :=
  b.length=d ∧ ∀ t∈b, tag t=a

theorem once {b : Tile} (v : Uniform a d b) :
    (rows (cuts a d)).count b = 1 := by
  induction d generalizing b with
  | zero =>
    have w := List.eq_nil_of_length_eq_zero v.1
    subst b
    rfl
  | succ d ih =>
    cases b with
    | nil => cases v.1
    | cons s b =>
      have w := v.2 s (by simp)
      have p : Uniform a d b :=
        ⟨Nat.succ.inj v.1,fun t m => v.2 t (List.mem_cons_of_mem _ m)⟩
      rw [cuts,show rows (front (.one a) (cuts a d) ++ front (.omitOne a) (cuts a d)) =
        rows (front (.one a) (cuts a d)) ++ rows (front (.omitOne a) (cuts a d)) by
          simp only [rows,List.map_append],List.count_append,above,above,ih p]
      cases s with
      | one i | omitOne i =>
        change i=a at w
        subst i
        simp

theorem outside {b : Tile} (v : ¬ Uniform a d b) : (rows (cuts a d)).count b = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro w
  obtain ⟨c,k,rfl⟩ := List.mem_map.mp w
  exact v ⟨length c,label a d c k⟩

theorem status {b c : Tile} (v : ∀ s, b.count s = c.count s) (u : Uniform a d b) :
    Uniform a d c := by
  have k := census b
  have q := census c
  simp only [rank,tri,ones,pairs,v] at k
  simp only [rank,tri,ones,pairs] at q
  refine ⟨q.symm.trans (k.trans u.1),?_⟩
  intro s m
  apply u.2 s
  apply List.count_pos_iff.mp
  rw [v]
  exact List.count_pos_iff.mpr m

theorem invariant (a : Hue) (d : Nat) : Symmetric (rows (cuts a d)) := by
  intro b c v
  by_cases q : Uniform a d b
  · rw [once q,once (status v q)]
  have w : ¬Uniform a d c := fun k => q (status (fun s => (v s).symm) k)
  rw [outside q,outside w]

end Ternary.Waterdove
