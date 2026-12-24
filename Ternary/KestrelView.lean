import Ternary.KestrelCell

/-! Three- and four-axis restrictions in the original coordinates. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem view3 (h : Double L) (st : s≠t) (sj : s≠j) (tj : t≠j) (u v w : Letter) :
    ∃ A : List (Box 3), Double A ∧
      ∀ f : Nat → Nat, cell L s t j u v w (fun x => f (back s t j x)) =
        total A (fun y => f (pairs y)) := by
  obtain ⟨g,e⟩ := Joint.keep s t st
  obtain ⟨k,d⟩ := retained st sj tj g e
  refine ⟨_,restrict_double (restrict_double (restrict_double h s u) g v) k w,?_⟩
  intro f
  rw [restrict_total,restrict_total,restrict_total]
  unfold cell ht
  apply congrArg (total L); funext x
  have r := pairs_shrink (shrink (shrink x s) g) k
  rw [d] at r
  have z := rest x s t g e
  unfold bit at z
  have q : back s t j x = pairs (shrink (shrink (shrink x s) g) k) := by
    unfold back front bit; omega
  simp only [q,d,e]

theorem view4 (h : Double L) (st : s≠t) (sj : s≠j) (tj : t≠j)
    (sa : s≠a) (ta : t≠a) (ja : j≠a) (u v w z : Letter) :
    cell L s t j u v w (fun x => ht x a z * 2^(back s t j x-bit x a)) = 18 := by
  obtain ⟨g,e⟩ := Joint.keep s t st
  obtain ⟨k,d⟩ := retained st sj tj g e
  obtain ⟨i,r⟩ := retained st sa ta g e
  have ki : k ≠ i := by
    intro y; subst i
    let f (m : I) : Side := if m=j then .one 0 else .one 1
    have z' := (d (word f)).symm.trans (r (word f))
    simp [Cedar.get,f,Ne.symm ja] at z'
  obtain ⟨l,p⟩ := Joint.keep k i ki
  have b := volume (restrict_double (restrict_double (restrict_double (restrict_double h s u)
    g v) k w) l z)
  rw [restrict_total,restrict_total,restrict_total,restrict_total] at b
  refine Eq.trans ?_ b
  unfold cell ht
  apply congrArg (total L); funext x
  have y := pairs_shrink (shrink (shrink x s) g) k
  have m := pairs_shrink (shrink (shrink (shrink x s) g) k) l
  rw [d] at y
  rw [p,r] at m
  have n := rest x s t g e
  unfold bit at n
  have q : back s t j x-bit x a =
      pairs (shrink (shrink (shrink (shrink x s) g) k) l) := by
    unfold back front bit; omega
  simp only [q,p,r,d,e]

theorem back_eq (h : Six s t j a b c) (x : Box 6) :
    back s t j x = bit x a + bit x b + bit x c := by
  unfold back front; rw [h.mass]; omega

theorem front_cap (s t j : I) (x : Box 6) : front s t j x ≤ 3 := by
  unfold front; have := bitTwo x s; have := bitTwo x t; have := bitTwo x j; omega

theorem back_cap (h : Six s t j a b c) (x : Box 6) : back s t j x ≤ 3 := by
  rw [back_eq h]; exact front_cap a b c x

theorem volume3 (h : Double L) (z : Six s t j a b c) (u v w : Letter) :
    count L s t j 0 u v w + 2*count L s t j 1 u v w +
      4*count L s t j 2 u v w + 8*count L s t j 3 u v w = 54 ∧
    11 ≤ count L s t j 0 u v w + count L s t j 1 u v w +
      count L s t j 2 u v w + count L s t j 3 u v w := by
  obtain ⟨A,g,T⟩ := view3 h z.1 z.2.1 z.2.2.2.2.2.1 u v w
  have d := T (fun k => 2^k)
  have l := T (fun _ => 1)
  rw [volume g] at d
  rw [total_const,Nat.one_mul] at l
  have cl := cert3.sound g
  unfold count rk
  simp only [← cell_scale,← cell_add]
  constructor
  · refine Eq.trans (cell_eq ?_) d
    intro x _ _ _ _
    have : ∀ r : Nat, r≤3 → mark r 0 + 2*mark r 1 + 4*mark r 2 + 8*mark r 3 = 2^r := by
      intro r p; have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> rfl
    exact this _ (back_cap z x)
  · refine Nat.le_trans cl (Nat.le_of_eq (l.symm.trans (cell_eq ?_)))
    intro x _ _ _ _
    have := back_cap z x
    unfold mark; split <;> split <;> split <;> split <;> omega

end Ternary.Kestrel
