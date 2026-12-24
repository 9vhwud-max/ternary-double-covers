import Ternary.ThornPivot

/-! The special axis: two cheap rows exclude any rank-one residual term. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def Band.tag (a : Band) : Label := ⟨a.tot,a.id⟩

theorem j_ticket {A : List (Box 4)} {V : Band} (h : Double A) (l : Jlink (band (table A)))
    (b : V.tot=41) (c : (band (table A)).ltEq V=true) :
    Registered jGoal jShelf V.id (band (table A)).tag := by
  have s : (band (table A)).tot ≤ V.tot := by
    rw [band_le] at c
    simp only [Band.tot,Col.tot]
    omega
  refine ⟨?_,?_,?_,Band.inCap c (by omega),Band.tidy (by omega)⟩
  · simp only [Band.tag,band_size]; exact four_exact.2 _ h
  · simp only [Band.tag,band_size]; intro m
    exact ((small21 h m).j l).1
  · simp only [Band.tag,band_size]; intro m
    exact (small22 h m).j l

variable {L : List (Box 5)} {v : Fin 3} {f : Mat} {x y z : Band}

theorem j_force (a : x.ltEq f.jv=true) (b : y.ltEq f.jv=true) (c : z.ltEq f.jv=true)
    (e : f.ju=(x.plus y).plus z)
    (l : 21 ≤ x.tot) (m : 21 ≤ y.tot) (n : 21 ≤ z.tot)
    (i : x.tot ≤ 22 → Jcheap x) (j : y.tot ≤ 22 → Jcheap y) (k : z.tot ≤ 22 → Jcheap z) :
    (f.ju.tot ≤ 66 → f.b.o=0) ∧
    (f.ju.tot ≤ 68 → 7 ≤ f.jv.r.z ∧ 5 ≤ f.jv.l.h ∧ 5 ≤ f.jv.r.h) := by
  have g : f.jv.l.o+f.b.o=x.l.o+y.l.o+z.l.o := congrArg (fun u => u.l.o) e
  rw [e,band_plus,band_plus]
  rw [band_le] at a b c
  unfold Jcheap at i j k
  constructor
  · intro w
    have t : (x.tot ≤ 22 ∧ y.tot ≤ 22) ∨
        (x.tot ≤ 22 ∧ z.tot ≤ 22) ∨ (y.tot ≤ 22 ∧ z.tot ≤ 22) := by omega
    rcases t with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · have := i r; have := j s; omega
    · have := i r; have := k s; omega
    · have := j r; have := k s; omega
  · intro w
    rcases (show x.tot ≤ 22 ∨ y.tot ≤ 22 ∨ z.tot ≤ 22 by omega) with r|r|r
    · have := i r; omega
    · have := j r; omega
    · have := k r; omega

theorem Marked.across {p q r : Part} (h : Marked L v) (t : Shared (matrix L) p q r) :
    Across (matrix L) := by
  have d (u) := restrict_double h.cover 3 u
  have c (u : Fin 3) : (Bcut L 3 u).ltEq (matrix L).jv=true := cut_band_le L 3 u
  have a : (matrix L).jv.tot=41 := by
    rw [← h.mass]
    simp only [Mat.jv,Mat.tot,Band.tot,Col.plus,Col.tot]
    omega
  have ticket (u : Fin 3) :
      Registered jGoal jShelf (matrix L).jv.id (Bcut L 3 u).tag :=
    j_ticket (d u) (h.special u) a (c u)
  have e (u) : (Bcut L 3 u).tot ≤ 22 → Jcheap (Bcut L 3 u) :=
    j_small (d u) (h.special u)
  obtain ⟨few,small⟩ := j_force (c 0) (c 1) (c 2) (ju_sum L)
    (ticket 0).lo (ticket 1).lo (ticket 2).lo (e 0) (e 1) (e 2)
  refine ⟨by rw [ju_width]; exact h.bound 3,?_,few,small,band_rent h.cover (ju_sum L),
    t.price,price h.cover,?_⟩
  · have := (Mat.account h.total).1; have := t.bottom
    unfold Slot.top
    omega
  · rw [ju_sum,band_plus,band_plus]
    apply accept_sum (ticket 0) (ticket 1) (ticket 2)
    have z := congrArg Band.id (ju_sum L)
    rw [Mat.ju,Band.plusID,Band.plusID,Band.plusID] at z
    exact z

end Ternary.Thorn
