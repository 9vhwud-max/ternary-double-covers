import Ternary.PeafowlVote

/-! Testing simultaneous completions on five axes. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- A bow tie: two directed triangles meeting just at the first axis. -/
structure Bow (T : α → α → Bool) (a b c d e : α) : Prop where
  first : Tri T a b c
  last : Tri T a d e
  bd : b ≠ d
  be : b ≠ e
  cd : c ≠ d
  ce : c ≠ e

def Allows (v : Option Bool) (x : Bool) : Prop := v = none ∨ v = some x

theorem Bow.cut (h : Bow T a b c d e) (R : Rows S T) (hv : S v)
    (n : v ≠ fan T a b c) (m : v ≠ fan T a d e)
    (outside : ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → i ≠ e → v i ≠ none) :
    Allows (v b) (vote true (!T b d) (!T b e)) →
    Allows (v c) (vote false (T d c) (!T c e)) →
    Allows (v d) (vote true (T b d) (!T d c)) →
    Allows (v e) (vote false (T b e) (T c e)) → False := by
  let u := fan T a b c
  let w := fan T a d e
  have hu : Marks u a b c := fan_marks T _ _ _
  have hw : Marks w a d e := fan_marks T _ _ _
  have xb := R.outside (R.corner h.last) hw h.last
    (Ne.symm (h.first.ne R)) h.bd h.be
  have xc := R.outside (R.corner h.last) hw h.last
    (h.first.turn.turn.ne R) h.cd h.ce
  have xd := R.outside (R.corner h.first) hu h.first
    (Ne.symm (h.last.ne R)) (Ne.symm h.bd) (Ne.symm h.cd)
  have xe := R.outside (R.corner h.first) hu h.first
    (h.last.turn.turn.ne R) (Ne.symm h.be) (Ne.symm h.ce)
  rw [h.first.ab, R.skew (Ne.symm h.bd), R.skew (Ne.symm h.be)] at xb
  rw [h.first.turn.turn.back R, R.skew (Ne.symm h.ce)] at xc
  rw [h.last.ab, R.skew h.cd] at xd
  rw [h.last.turn.turn.back R] at xe
  intro pb pc pd pe
  have t : Together v u w := by
    intro i
    by_cases f : i = a
    · subst i; exact .inr (.inr (hu.dot.trans hw.dot.symm))
    by_cases g : i = b
    · subst i; exact Or.imp (fun z => z.trans hu.turn.dot.symm)
        (fun z => .inl (z.trans xb.symm)) pb
    by_cases k : i = c
    · subst i; exact Or.imp (fun z => z.trans hu.turn.turn.dot.symm)
        (fun z => .inl (z.trans xc.symm)) pc
    by_cases l : i = d
    · subst i; exact Or.elim pd (fun z => .inr (.inl (z.trans hw.turn.dot.symm)))
        (fun z => .inl (z.trans xd.symm))
    by_cases r : i = e
    · subst i; exact Or.elim pe (fun z => .inr (.inl (z.trans hw.turn.turn.dot.symm)))
        (fun z => .inl (z.trans xe.symm))
    exact binary (outside i f g k l r) (hu.out f g k) (hw.out f l r)
  have eq : u = w := (R.flat hv (R.corner h.first) (R.corner h.last) t).left n m
  exact hw.out (Ne.symm (h.first.ne R)) h.bd h.be ((congrFun eq b).symm.trans hu.turn.dot)

theorem ray_not_fan (h : Tri T a b c) (R : Rows S T) (i : α) :
    ray T i ≠ fan T a b c := by
  intro he
  have g := fan_marks T a b c
  by_cases f : i = a
  · subst i
    have p := g.turn.dot
    simp [← he, ray_at T (h.ne R)] at p
  · have p := g.dot
    simp [← he, ray_at T f] at p

theorem Bow.cut_one (h : Bow T a b c d e) (R : Rows S T) {k : α}
    (hk : k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e) :
    Allows (ray T k b) (vote true (!T b d) (!T b e)) →
    Allows (ray T k c) (vote false (T d c) (!T c e)) →
    Allows (ray T k d) (vote true (T b d) (!T d c)) →
    Allows (ray T k e) (vote false (T b e) (T c e)) → False := by
  apply h.cut R (R.row k) (ray_not_fan h.first R _) (ray_not_fan h.last R _)
  intro i ha hb hc hd he
  have ne : k ≠ i := by
    rintro rfl
    rcases hk with x|x|x|x|x <;> contradiction
  simp [ray_at T ne]

end Ternary.Peafowl
