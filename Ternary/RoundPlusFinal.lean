import Ternary.RoundPlusLocal
/-! Across islands, the charge is now independent of the number
of holes. Keep both the surplus and the outside thin fees. -/
namespace Ternary.Active.Refine.Foot.Offset.RP
open Chart Lower Corner Cascade Toll Toll.Contact RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


private theorem masked (h : Double L) (A B C D E : Nat) (ok : B + 8*C ≤ A) (ok2 : A ≤ D)
    (perIsland : ∀ K a i, Island L K a i →
       A*census 1 1 K + B*subtotal K (single L) + C*subtotal K (thinMass L) ≤
       D*subtotal K (count L) + E*subtotal K (lateHole L)) :
    A*census 1 1 (needy L) + B*subtotal (needy L) (single L) + C*subtotal (needy L) (thinMass L) ≤
    D*subtotal (needy L) (count L) +
      E*subtotal (needy L) (lateHole L) := by
  let R := needy L
  let f (x : Window d) := A + B*single L x + C*thinMass L x
  let g (x : Window d) := D*count L x + E*lateHole L x
  suffices subtotal R f ≤ subtotal R g by
    simp only [subtotal,f,g,R,Nat.mul_add,Nat.mul_left_comm _ B,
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
    have := Nat.mul_le_mul_right (count L x) ok2
    unfold f g
    omega
  obtain ⟨i,hi⟩ := live_at h z
  have fix (x) (m : K x ≠ 0) := (fixed_outside hi (path a x ha m)).1
  have s : Island L K a i := ⟨b,cl,by have := b a; omega,z,hi,fun x => path a x ha,fix,
    size_bound _ _ _ b fix⟩
  have e := perIsland K a i s
  simp only [f,g,Nat.mul_add,Nat.mul_left_comm _ B,
    Nat.mul_left_comm _ C,Nat.mul_left_comm _ D,Nat.mul_left_comm _ E,Nat.mul_comm _ A,
    census_add,census_mul] at loss
  exact Nat.not_le_of_lt loss e



theorem conserved (h : Double L) (w : Five L) :
    (3780*4^d + 216*census 1 1 (rest L) + 33*(surplus L + subtotal (rest L) (thinMass L)) ≤
      4155*(2^d*L.length)) ∧
    (7610*4^d + 437*census 1 1 (rest L) + 67*surplus L + 66*subtotal (rest L) (thinMass L)
        + 2^d*Lower.total L thinFee < 8365*(2^d*L.length)) := by
  have bound (x) : 2*single L x ≤ count L x := by
    have p : count L x%4+2*carry L x=2 := carry_formula h x
    unfold single; split <;> omega
  have up := census_mono 1 1 (fun x => Nat.mul_le_mul_left (rest L x) (bound x))
  simp only [Nat.mul_left_comm _ 2,census_mul] at up
  change 2*subtotal (rest L) (single L) ≤ subtotal (rest L) (count L) at up
  have ext : 120*subtotal (rest L) (count L) = 120*census 1 1 (rest L) +
      40*subtotal (rest L) (single L) + subtotal (rest L) (thinMass L) + surplus L := by
    have := needy_rest h
    unfold surplus due rest at *
    omega
  have n := masked h 756 330 0 831 270 (by decide) (by decide)
    (fun _ _ _ s => by simpa only [Nat.zero_mul,Nat.add_zero] using (island h w s).1)
  have r := masked h 7610 3317 1 8365 2713 (by decide) (by decide)
    (fun _ _ _ s => by simpa only [Nat.one_mul] using (island h w s).2)
  have l : census 1 1 (late L) = census 1 1 (lateHole L) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold lateHole emptyAt occupied; split <;> simp
  have c := census_mono 1 1 (late_single L)
  have b := late_occupied h w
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
  unfold rest at *
  omega


private theorem unequal (d m : Nat) : 252*2^d ≠ 277*m := by
  induction d generalizing m with
  | zero => simp only [Nat.pow_zero]; omega
  | succ d ih =>
    rw [Nat.pow_succ]
    intro e
    apply ih (m/2)
    omega

theorem uniform (h : Double L) (w : Five L) : 252*2^d < 277*L.length := by
  apply Nat.lt_of_le_of_ne _ (unequal _ _)
  have := (conserved h w).1
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm]
  omega

theorem enough (h : Double L) (w : Five L)
    (credit : 755*4^d ≤ 437*census 1 1 (rest L) + 67*surplus L +
        66*subtotal (rest L) (thinMass L) + 2^d*Lower.total L thinFee) :
    2^d < L.length := by
  have := (conserved h w).2
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

end Ternary.Active.Refine.Foot.Offset.RP
