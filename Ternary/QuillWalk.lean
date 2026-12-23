import Ternary.QuillSteps

/-! Every simultaneous five-axis table has a path in the numerical search. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {a b v x y z : P4}

theorem capWithin (p : fits4 a b = true) : Within a b := by
  simp only [fits4,Xylem.fits,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,
    ⟨⟨⟨⟨⟨⟨h8,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩ := p
  intro i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14 | exact h15)

theorem within_ceiling (a b : P4) :
    Within (roundUp (massRow a b)) (add4 a b) := by
  intro i
  have t (r : P4) : tick (roundUp r) i = (tick r i+1)/2 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [t,massRow,tick_add,tick_add,tick_add]
  omega

theorem within_max (p : Within a v) (q : Within b v) : Within (componentMax a b) v := by
  intro i
  have t : tick (componentMax a b) i = max (tick a i) (tick b i) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [t]
  exact Nat.max_le.mpr ⟨p i,q i⟩

theorem within_mass (p : Within a v) (q : mass4 v < 128) : mass4 a < 128 := by
  rw [within_minus p,plus_size] at q
  omega

theorem start_path (w : Row a b x y z) (p : mass4 (add4 a b) ≤ 41) :
    ∃ c, Within c (add4 a b) ∧ start (pack x) (pack y) (pack z) = pack c := by
  have m : mass4 (add4 a b) < 128 := by omega
  have n : mass4 (massRow a b) < 128 := by
    rw [massRow,plus_size,plus_size]; rw [plus_size] at p; omega
  have px := capWithin w.px
  have py := capWithin w.py
  have pz := capWithin w.pz
  have pc := within_ceiling a b
  have d := within_max px py
  have e := within_max pz pc
  refine ⟨_,within_max d e,?_⟩
  rw [start,← pack_plus,← pack_plus,← w.total,
      half_ok n,max_ok (within_mass px m) (within_mass py m),
      max_ok (within_mass pz m) (within_mass pc m),
      max_ok (within_mass d m) (within_mass e m)]

private theorem explore_ok (u v : P4) (n : Nat) (t : Thin v)
    (size : mass4 u < 128) (total : u = add4 v b)
    (finish : done (pack u) (pack v) = true)
    {c e : P4} {j : Nat} (h : v = add4 c e) (r : mass4 e = n)
    (l : Later e j) : explore n (pack u) (pack c) j = true := by
  induction n generalizing c e j with
  | zero =>
    rw [null_mass r] at h
    subst c
    rw [explore,t.word.1,finish,Bool.true_and]
  | succ n ih =>
    have cut : Thin (add4 c e) := h ▸ t
    have thin : Thin c := cut.down
    have budget := thin.word.2
    obtain ⟨i,f,lo,hi,eq,late⟩ := next_unit (by omega : 0 < mass4 e) l
    have pay : height c + height e ≤ 103 := by
      simpa only [height_add] using cut.rate
    have up : tier i ≤ remRoom (pack c)/(n+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<n+1)).mpr
      rw [Nat.mul_comm,← r]; omega
    have step : v = add4 (add4 c (atom i)) f := by rw [h,eq,Cedar.plus_assoc]
    have cap : fits4 (add4 c (atom i)) u = true := by
      rw [total,step,Cedar.plus_assoc]; apply fits4_plus
    have yes := sub_ok cap size
    rw [pack_plus] at yes
    have mr : mass4 f = n := by
      rw [eq,plus_size,mass_atom] at r; omega
    have pass := ih step mr late
    rw [pack_plus] at pass
    rw [explore,thin.word.1,Bool.true_and]
    exact List.any_eq_true.mpr ⟨_,step_option lo up,by rw [Bool.and_eq_true]; exact ⟨yes,pass⟩⟩

theorem test_ok {w : Grid} (g : Actual w) (p : Row w.1 w.2 x y z)
    (l : Thin (add4 w.1 w.2)) (pay : 1374 ≤ bill w) :
    test (pack x) (pack y) (pack z) = true := by
  have m := g.size
  have n : mass4 (massRow w.1 w.2) < 128 := by
    rw [massRow,plus_size,plus_size]; omega
  obtain ⟨c,h,eq⟩ := start_path p l.size
  have a := within_minus h
  have mr : mass4 (add4 w.1 w.2) = 41 := (plus_size _ _).trans m
  rw [a,plus_size] at mr
  have goal : done (pack (massRow w.1 w.2)) (pack (add4 w.1 w.2)) = true := by
    rw [done,massRow,pack_plus,pack_plus,pack_plus,
      show 2*(pack w.1 + pack w.2)-(pack w.1+(pack w.2+pack w.2))=pack w.1 by omega,
      show pack w.1+(pack w.2+pack w.2)-(pack w.1+pack w.2)=pack w.2 by omega,
      pack_inverse (a:=w.1) (by omega),pack_inverse (a:=w.2) (by omega)]
    rw [audit,Bool.and_eq_true]
    exact ⟨decide_eq_true pay,survey_ok g false⟩
  rw [test,eq,← pack_plus,← pack_plus,← p.total]
  refine explore_ok _ _ _ l n (Cedar.plus_assoc w.1 w.2 w.2).symm goal a ?_ ?_
  · rw [mass_code (by omega : mass4 c < 128)]; omega
  exact fun _ _ => Nat.zero_le _

end Ternary.Quill
