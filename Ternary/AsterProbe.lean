import Ternary.AsterRay

/-! A row forces an event when avoiding it on all three letters is
incompatible with the two shorter faces and the residual support. -/
namespace Ternary.Aster
open Lower Chart Joint Support Wren Xylem
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

def bright (x : P3) :=
  decide (x.1.1.1 = 0 ∧ x.1.2.1 = 0 ∧
    ((x.1.1.2 = 0 ∧ x.1.2.2%2 = 0 ∧ x.2.1.1 + 2*x.2.1.2 < 9) ∨
     (x.1.1.2 = 3 ∧ x.1.2.2 = 3 ∧ x.2.1.1 + 2*x.2.1.2 = 0)))

def dark (x : P3) := decide (x.1.2.1 + x.1.2.2 = 0)

theorem bright_ok {A : List (Box 3)} (h : Double A) (p : bright (raw3 A) = true)
    (v : Fin 3) : 0 < Y A 0 1 v := by
  rw [raw_view] at p
  unfold bright at p
  have p := of_decide_eq_true p
  change C A 0 = 0 ∧ Xi A 1 = 0 ∧ ((Xi A 0 = 0 ∧ Xij A 0 1 % 2 = 0 ∧
      Xi A 2 + 2*Xij A 0 2 < 9) ∨ (Xi A 0 = 3 ∧ Xij A 0 1 = 3 ∧ Xi A 2 + 2*Xij A 0 2 = 0)) at p
  have g : budget1 A 0 = Xi A 1 + 2*Xij A 0 1 + Xi A 2 + 2*Xij A 0 2 := by
    have a := Y_sum A 0 1 (by decide)
    have b := Y_sum A 0 2 (by decide)
    have f : Wren.Frame 0 1 2 := by unfold Wren.Frame; decide
    simp only [budget1,sum3,← two_columns A f] at a b ⊢
    omega
  rcases p with ⟨a,j,⟨i,d,l⟩|⟨i,d,l⟩⟩
  · exact blank_lit h (by decide) a i j d (by omega) v
  have := centre_lit h (by decide) a i j d (by omega) v
  omega

theorem dark_ok (A : List (Box 3)) (p : dark (raw3 A) = true)
    (v : Fin 3) : Y A 0 1 v = 0 := by
  rw [raw_view] at p
  unfold dark at p
  have p := of_decide_eq_true p
  change Xi A 1 + Xij A 0 1 = 0 at p
  have := Y_cap A 0 1 (by decide) v
  omega

def shortRows := small11 ++ small12

def escapes (u v : P3) (f : P3 → Bool) :=
  decide (37 ≤ wt u) || shortRows.any (fun x =>
    !f x && fits x v && decide (3*wt x ≤ wt u) &&
    shortRows.any (fun y =>
      !f y && fits y v && decide (wt x ≤ wt y ∧ wt x + 2*wt y ≤ wt u) &&
      (let w := add x y
       fits w u && (let z := minus u w; !f z && fits z v && accepted z))))

variable {u v x y z : P3}

theorem sorted_escape (h : Row u v x y z) (f : P3 → Bool)
    (a : wt x ≤ wt y) (b : wt y ≤ wt z) (px : f x = false)
    (py : f y = false) (pz : f z = false) : escapes u v f = true := by
  simp only [escapes,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  by_cases high : 37 ≤ wt u
  · exact .inl high
  have sz := h.size
  have lo := h.p.floor
  have mem {w} (g : Xylem.Plane w) (lw : 11 ≤ wt w) (up : wt w ≤ 12) :
      w ∈ shortRows := by
    rw [shortRows,List.mem_append]
    by_cases t : wt w = 11
    · exact .inl (g.opt t)
    exact .inr (g.near (by omega))
  have mx := mem h.p lo (by omega)
  have my := mem h.q h.q.floor (by omega)
  refine .inr ⟨x,mx,?_⟩
  have sc : 3*wt x ≤ wt u := by omega
  have sy : wt x ≤ wt y ∧ wt x + 2*wt y ≤ wt u := by omega
  simp only [px,h.px,sc,Bool.not_false,decide_true,Bool.true_and]
  refine List.any_eq_true.mpr ⟨y,my,?_⟩
  rw [decide_eq_true sy]
  simp only [py,h.py,h.total,fits_add,cancel,pz,h.pz,h.r.low,
    Bool.not_false,Bool.true_and]

theorem forced (h : Row u v x y z) (f : P3 → Bool) (no : escapes u v f = false) :
    f x = true ∨ f y = true ∨ f z = true := by
  apply Classical.byContradiction
  intro e
  have px : f x = false := by cases g : f x; rfl; exact False.elim (e (.inl g))
  have py : f y = false := by cases g : f y; rfl; exact False.elim (e (.inr (.inl g)))
  have pz : f z = false := by cases g : f z; rfl; exact False.elim (e (.inr (.inr g)))
  have absurd {p q r} (row : Row u v p q r) (t : wt p ≤ wt q ∧ wt q ≤ wt r)
      (g : f p = false) (j : f q = false) (l : f r = false) : False := by
    have := sorted_escape row f t.1 t.2 g j l
    rw [no] at this; contradiction
  have alt : (wt x ≤ wt y ∧ wt y ≤ wt z) ∨ (wt x ≤ wt z ∧ wt z ≤ wt y) ∨
      (wt y ≤ wt x ∧ wt x ≤ wt z) ∨ (wt y ≤ wt z ∧ wt z ≤ wt x) ∨
      (wt z ≤ wt x ∧ wt x ≤ wt y) ∨ (wt z ≤ wt y ∧ wt y ≤ wt x) := by omega
  rcases alt with t|t|t|t|t|t
  · exact absurd h t px py pz
  · exact absurd h.back t px pz py
  · exact absurd h.flip t py px pz
  · exact absurd h.flip.back t py pz px
  · exact absurd h.back.flip t pz px py
  · exact absurd h.back.flip.back t pz py px

def coexist (x : P4) :=
  escapes (mass (l400 x) (l401 x)) (add (l400 x) (l401 x)) bright ||
  escapes (mass (l410 x) (l411 x)) (add (l410 x) (l411 x)) dark

theorem linked {L : List (Box 4)} (h : Double L) : coexist (table L) = true := by
  suffices g : coexist (table L) ≠ false by
    cases e : coexist (table L)
    · exact False.elim (g e)
    rfl
  intro no
  simp only [coexist,Bool.or_eq_false_iff] at no
  obtain ⟨v,hv⟩ : ∃ v, bright (raw3 (restrictList L 0 v)) = true := by
    rcases forced (axis_row h 0) bright no.1 with g|g|g
    · exact ⟨0,g⟩
    · exact ⟨1,g⟩
    · exact ⟨2,g⟩
  obtain ⟨w,hw⟩ : ∃ w, dark (raw3 (restrictList L 1 w)) = true := by
    rcases forced (axis_row h 1) dark no.2 with g|g|g
    · exact ⟨0,g⟩
    · exact ⟨1,g⟩
    · exact ⟨2,g⟩
  have t := bright_ok (restrict_double h 0 v) hv w
  rw [cross L v w,dark_ok _ hw] at t
  omega

end Ternary.Aster
