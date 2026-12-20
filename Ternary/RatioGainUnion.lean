import Ternary.RatioGainFinal
/-! Keep the entire adjusted complement when using rounded prices.
Its unspent credit is independent of the choice of a carrier catalogue. -/
namespace Ternary.Active.Refine.Foot.Offset.RG
open Chart Lower Corner Cascade Toll Toll.Contact SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


noncomputable def rest (L : List (Box d)) := Cascade.outside (needy L)

private theorem masked (h : Double L) (A B C D E : Nat) (ok : B + 8*C ≤ A)
    (perIsland : ∀ K a i, Island L K a i →
       A*census 1 1 K + B*subtotal K (single L) + C*subtotal K (thinMass L) ≤
       A*subtotal K (count L) + D*subtotal K (emptyAt L) + E*subtotal K (lateHole L)) :
    A*census 1 1 (needy L) + B*subtotal (needy L) (single L) + C*subtotal (needy L) (thinMass L) ≤
    A*subtotal (needy L) (count L) + D*subtotal (needy L) (emptyAt L) +
      E*subtotal (needy L) (lateHole L) := by
  let R := needy L
  let f (x : Window d) := A + B*single L x + C*thinMass L x
  let g (x : Window d) := A*count L x + D*emptyAt L x + E*lateHole L x
  suffices subtotal R f ≤ subtotal R g by
    simp only [subtotal,f,g,R,Nat.mul_add,Nat.mul_left_comm _ A,Nat.mul_left_comm _ B,
      Nat.mul_left_comm _ C,Nat.mul_left_comm _ D,Nat.mul_left_comm _ E,Nat.mul_comm _ A,
      census_add,census_mul] at this
    exact this
  apply Nat.le_of_not_lt; intro bad
  unfold subtotal at bad
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  obtain ⟨x,t,k⟩ : ∃ x, K x ≠ 0 ∧ R x ≠ 0 := by
    apply Classical.byContradiction; intro n
    apply Nat.not_le_of_lt loss
    apply census_mono; intro x
    by_cases q : K x=0
    · simp [q]
    simp [show R x=0 from Classical.byContradiction fun p => n ⟨x,q,p⟩]
  have same (y) (u : Walk L x y) : R y = R x := by
    induction u with
    | here => rfl
    | step _ e v ih => exact (needy_closed L _ _ e v).trans ih
  have eq (y) : K y * R y = K y := by
    by_cases n : K y=0
    · simp [n]
    have p : R x=1 := by have z : R x≤1 := needy_bin L x; omega
    rw [same _ (path x y t n),p,Nat.mul_one]
  simp only [←Nat.mul_assoc (K _) (R _),eq] at loss
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss
    apply census_mono; intro x
    by_cases n : K x = 0
    · simp [n]
    apply Nat.mul_le_mul_left
    have m : count L x ≠ 0 := fun e => no ⟨x,n,e⟩
    have u : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    have s : single L x ≤ 1 := by unfold single; split <;> omega
    have t : thinMass L x ≤ 4*count L x := by
      unfold count thinMass
      rw [←total_scale]
      apply total_le; intro b _
      rw [Nat.mul_comm (oddHit _ _)]
      apply Nat.mul_le_mul_right; unfold thinFee; split <;> (try split) <;> omega
    have y := Nat.mul_le_mul_left B s
    have r := Nat.mul_le_mul_left C t
    rw [←Nat.mul_assoc,Nat.mul_comm C 4] at r
    have q := Nat.mul_le_mul_left (A-4*C) (show 2 ≤ count L x by omega)
    rw [Nat.sub_mul (A) (4*C) (count L x)] at q
    have e := Nat.mul_le_mul_right (count L x) (show 4*C ≤ A by omega)
    unfold f g
    omega
  obtain ⟨i,hi⟩ := live_at h z
  have fix (x) (m : K x ≠ 0) := (fixed_outside hi (path a x ha m)).1
  have s : Island L K a i := ⟨b,cl,by have := b a; omega,z,hi,fun x => path a x ha,fix,
    size_bound _ _ _ b fix⟩
  have e := perIsland K a i s
  simp only [f,g,Nat.mul_add,Nat.mul_left_comm _ A,Nat.mul_left_comm _ B,
    Nat.mul_left_comm _ C,Nat.mul_left_comm _ D,Nat.mul_left_comm _ E,Nat.mul_comm _ A,
    census_add,census_mul] at loss
  exact Nat.not_le_of_lt loss e


theorem localPair (h : Double L) (w : Five L) :
    (1920*census 1 1 (needy L) + 676*subtotal (needy L) (single L) + subtotal (needy L) (thinMass L) ≤
      1920*subtotal (needy L) (count L) + 318*subtotal (needy L) (emptyAt L) +
      552*subtotal (needy L) (lateHole L)) ∧
    (5160*census 1 1 (needy L) + 1748*subtotal (needy L) (single L) + 29*subtotal (needy L) (thinMass L) ≤
      5160*subtotal (needy L) (count L) + 856*subtotal (needy L) (emptyAt L) +
      1428*subtotal (needy L) (lateHole L)) := by
  constructor
  · simpa only [Nat.one_mul] using masked h 1920 676 1 318 552 (by decide)
      (fun _ _ _ s => by simpa only [Nat.one_mul] using (rounded h w s).1)
  exact masked h 5160 1748 29 856 1428 (by decide) (fun _ _ _ s => (rounded h w s).2)

theorem complement (h : Double L) :
    (1920*census 1 1 (rest L) + 676*subtotal (rest L) (single L) + subtotal (rest L) (thinMass L)
       + 15*surplus L + 44*census 1 1 (rest L) ≤
      1920*subtotal (rest L) (count L) + 318*subtotal (rest L) (emptyAt L)) ∧
    (5160*census 1 1 (rest L) + 1748*subtotal (rest L) (single L) + 29*subtotal (rest L) (thinMass L)
       + 42*surplus L + 52*census 1 1 (rest L) ≤
      5160*subtotal (rest L) (count L) + 856*subtotal (rest L) (emptyAt L)) := by
  have bound (x) : 2 ≤ count L x + 2*emptyAt L x ∧ single L x ≤ 1 := by
    have p : count L x%4+2*carry L x=2 := carry_formula h x
    unfold emptyAt single
    split <;> split <;> omega
  have a := census_mono 1 1 (fun x => Nat.mul_le_mul_left (rest L x) (bound x).1)
  have b := census_mono 1 1 (fun x => Nat.mul_le_mul_left (rest L x) (bound x).2)
  simp only [Nat.mul_one,Nat.mul_add,Nat.mul_comm _ 2,Nat.mul_left_comm _ 2,census_add,census_mul] at a b
  change subtotal (rest L) (single L) ≤ census 1 1 (rest L) at b
  have z := needy_rest h
  unfold rest surplus due at *
  unfold subtotal at *
  omega

theorem conserved (h : Double L) (w : Five L) :
    (19212*4^d + 11*(2^d*Lower.total L thinFee) + 165*surplus L +
      484*census 1 1 (rest L) < 21120*(2^d*L.length)) ∧
    (51624*4^d + 319*(2^d*Lower.total L thinFee) + 462*surplus L +
      572*census 1 1 (rest L) < 56760*(2^d*L.length)) := by
  have n := localPair h w
  have r := complement h
  have l : census 1 1 (late L) = census 1 1 (lateHole L) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold lateHole emptyAt occupied; split <;> simp
  have c := census_mono 1 1 (late_single L)
  have b := late_occupied h w
  have z := five_balance h w
  have q := (Dispatch.mass h).1
  have p := compulsory h
  have g := partition (needy_bin L) (count L)
  rw [census_count] at g
  have t := partition (needy_bin L) (thinMass L)
  rw [thin_total] at t
  have a := partition (needy_bin L) (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const] at a
  rw [Nat.one_mul] at a
  change census 1 1 (needy L) + census 1 1 (rest L) = 4^d at a
  have f := partition (needy_bin L) (single L)
  have o := partition (needy_bin L) (lateHole L)
  have e := partition (needy_bin L) (emptyAt L)
  unfold holes at *
  unfold rest at *
  omega

theorem enough (h : Double L) (w : Five L)
    (credit : 5136*4^d ≤ 319*(2^d*Lower.total L thinFee) + 462*surplus L +
      572*census 1 1 (rest L)) : 2^d < L.length := by
  have := (conserved h w).2
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Active.Refine.Foot.Offset.RG
