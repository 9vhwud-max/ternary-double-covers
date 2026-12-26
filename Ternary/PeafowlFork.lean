import Ternary.PeafowlBow

/-! No two directed triangles can meet at just one vertex. -/
namespace Ternary.Peafowl
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {α : Type} {S : Tile α → Prop} {T : α → α → Bool}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- The entire finite step uses the four unconstrained arrows. -/
theorem sixteen (x y z t : Bool)
    (na : vote true (!x) (!y) = true → vote false z (!t) = false →
      vote true x (!z) = true → vote false y t = false → False)
    (nb : vote false z (!t) = true → vote true x (!z) = x → vote false y t = y → False)
    (nc : vote true (!x) (!y) = false → vote true x (!z) = !z → vote false y t = t → False)
    (nd : vote true (!x) (!y) = !x → vote false z (!t) = z → vote false y t = true → False)
    (ne : vote true (!x) (!y) = !y → vote false z (!t) = !t → vote true x (!z) = false → False) :
    y = true ∧ z = true := by
  cases x <;> cases y <;> cases z <;> cases t <;> first
    | exact ⟨rfl, rfl⟩
    | exact False.elim (na rfl rfl rfl rfl)
    | exact False.elim (nb rfl rfl rfl)
    | exact False.elim (nc rfl rfl rfl)
    | exact False.elim (nd rfl rfl rfl)
    | exact False.elim (ne rfl rfl rfl)

theorem Bow.force (h : Bow T a b c d e) (R : Rows S T) :
    T b e = true ∧ T d c = true := by
  have f := h.first
  have g := h.last
  have ha := h.cut_one R (k := a) (.inl rfl)
  have hb := h.cut_one R (k := b) (.inr (.inl rfl))
  have hc := h.cut_one R (k := c) (.inr (.inr (.inl rfl)))
  have hd := h.cut_one R (k := d) (.inr (.inr (.inr (.inl rfl))))
  have he := h.cut_one R (k := e) (.inr (.inr (.inr (.inr rfl))))
  rw [ray_at T (f.ne R), ray_at T (Ne.symm (f.turn.turn.ne R)),
    ray_at T (g.ne R), ray_at T (Ne.symm (g.turn.turn.ne R)), f.ab,
    f.turn.turn.back R, g.ab, g.turn.turn.back R] at ha
  rw [ray_self, ray_at T (f.turn.ne R), f.bc, ray_at T h.bd, ray_at T h.be] at hb
  rw [ray_at T (Ne.symm (f.turn.ne R)), f.turn.back R, ray_self, ray_at T h.cd,
    R.skew h.cd, ray_at T h.ce] at hc
  rw [ray_at T (Ne.symm h.bd), R.skew (Ne.symm h.bd),
    ray_at T (Ne.symm h.cd), ray_self, ray_at T (g.turn.ne R), g.bc] at hd
  rw [ray_at T (Ne.symm h.be), R.skew (Ne.symm h.be),
    ray_at T (Ne.symm h.ce), R.skew (Ne.symm h.ce),
    ray_at T (Ne.symm (g.turn.ne R)), g.turn.back R, ray_self] at he
  have v {p q : Bool} (s : q = p) : Allows (some p) q := .inr (congrArg some s.symm)
  have z (p : Bool) : Allows none p := .inl rfl
  exact sixteen (T b d) (T b e) (T d c) (T c e)
    (fun i j k l => ha (v i) (v j) (v k) (v l))
    (fun j k l => hb (z _) (v j) (v k) (v l))
    (fun i k l => hc (v i) (z _) (v k) (v l))
    (fun i j l => hd (v i) (v j) (z _) (v l))
    (fun i j k => he (v i) (v j) (v k) (z _))

theorem Rows.no_bow (R : Rows S T) (h : Bow T a b c d e) : False := by
  obtain ⟨y,z⟩ := h.force R
  have q : Tri T a b e := ⟨h.first.ab, y, h.last.ca⟩
  have s := fan_marks T a b e
  have n : fan T a b e ≠ fan T a b c := by
    intro eq
    exact (fan_marks T a b c).out (h.last.turn.turn.ne R) (Ne.symm h.be) (Ne.symm h.ce)
      ((congrFun eq e).symm.trans s.turn.turn.dot)
  have m : fan T a b e ≠ fan T a d e := by
    intro eq
    exact (fan_marks T a d e).out (Ne.symm (h.first.ne R)) h.bd h.be
      ((congrFun eq b).symm.trans s.turn.dot)
  apply h.cut R (R.corner q) n m (fun _ ha hb _ _ he => s.out ha hb he)
  · exact .inl s.turn.dot
  · right
    rw [R.outside (R.corner q) s q (h.first.turn.turn.ne R)
      (Ne.symm (h.first.turn.ne R)) h.ce, h.first.turn.turn.back R, h.first.bc, z,
      R.skew (Ne.symm h.ce)]
  · right
    rw [R.outside (R.corner q) s q (Ne.symm (h.last.ne R)) (Ne.symm h.bd)
      (h.last.turn.ne R), h.last.ab, h.last.turn.back R, z]
    rfl
  · exact .inl s.turn.turn.dot

end Ternary.Peafowl
