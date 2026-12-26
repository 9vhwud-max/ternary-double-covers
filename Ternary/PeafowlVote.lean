import Ternary.PeafowlTri

/-! An XOR identity for every extension, with uniqueness. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

def vote (x y z : Bool) := Bool.xor x (Bool.xor y z)

theorem result (x y z r : Bool)
    (lo : x = y → y = z → r ≠ x)
    (ha : y = true → z = false → r ≠ !x)
    (hb : z = true → x = false → r ≠ !y)
    (hc : x = true → y = false → r ≠ !z) :
    r = vote (!x) (!y) (!z) := by
  revert x y z r
  decide

theorem Rows.protest (R : Rows S T) (hw : S w) (s : Marks w a b c)
    (h : Tri T a b c)
    (g : i ≠ a) (j : i ≠ b) (k : i ≠ c)
    (hb : T i b = true) (hc : T i c = false) :
    w i ≠ some (!T i a) := by
  have t := R.block hw s g j k (R.row a) (by
    intro l hl
    have ne : a ≠ l := by rintro rfl; exact hl s.dot
    simp [ray_at T ne]) ⟨b, s.turn.dot, by simp [ray_at T (h.ne R)]⟩
    (.inl (ray_self T a))
    (.inr (by rw [ray_at T (h.ne R), h.ab, hb]))
    (.inr (by rw [ray_at T (Ne.symm (h.turn.turn.ne R)), h.turn.turn.back R, hc]))
  rw [ray_at T (Ne.symm g), R.skew (Ne.symm g)] at t
  exact t

theorem Rows.outside (R : Rows S T) (hw : S w) (s : Marks w a b c)
    (h : Tri T a b c) (g : i ≠ a) (j : i ≠ b) (k : i ≠ c) :
    w i = some (vote (T a i) (T b i) (T c i)) := by
  rw [R.skew (Ne.symm g), R.skew (Ne.symm j), R.skew (Ne.symm k)]
  cases he : w i with
  | none => exact False.elim (s.out g j k he)
  | some r =>
    congr 1
    apply result
    · intro e f u
      have z := R.block hw s g j k (R.ends (T i a)) (by simp [endpt])
        ⟨a, s.dot, by simp [endpt]⟩ (.inr rfl)
        (.inr (congrArg some e)) (.inr (congrArg some (e.trans f)))
      exact z (he.trans (congrArg some u))
    · intro p q e
      exact R.protest hw s h g j k p q (he.trans (congrArg some e))
    · intro p q e
      exact R.protest hw s.turn h.turn j k g p q (he.trans (congrArg some e))
    · intro p q e
      exact R.protest hw s.turn.turn h.turn.turn k g j p q (he.trans (congrArg some e))

noncomputable def fan (T : α → α → Bool) (a b c : α) : Tile α :=
  fun i => if On a b c i then none else some (vote (T a i) (T b i) (T c i))

theorem fan_marks (T : α → α → Bool) (a b c : α) : Marks (fan T a b c) a b c := by
  intro i
  by_cases p : On a b c i <;> simp [fan, p]

theorem Rows.fan_eq (R : Rows S T) (hw : S w) (s : Marks w a b c)
    (h : Tri T a b c) : w = fan T a b c := by
  funext i
  by_cases p : On a b c i
  · exact ((s i).mpr p).trans (((fan_marks T a b c) i).mpr p).symm
  have g : i ≠ a := fun z => p (.inl z)
  have j : i ≠ b := fun z => p (.inr (.inl z))
  have k : i ≠ c := fun z => p (.inr (.inr z))
  rw [R.outside hw s h g j k]
  simp [fan, p]

theorem Rows.corner (R : Rows S T) (h : Tri T a b c) :
    S (fan T a b c) := by
  obtain ⟨w, hw, hs⟩ := R.triple h
  rwa [R.fan_eq hw hs h] at hw

end Ternary.Peafowl
