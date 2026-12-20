import Ternary.RatioGainRound
/-! Simultaneous cross-island compensation using the late-rank ledger.
No restriction on the number of five-axis components or the arrows between them. -/
namespace Ternary.Active.Refine.Foot.Offset.RG
open Chart Lower Corner Cascade Toll Toll.Contact SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}


private theorem combine (h : Double L) (A B C D E : Nat) (ok : B + 8*C ≤ A)
    (perIsland : ∀ K a i, Island L K a i →
       A*census 1 1 K + B*subtotal K (single L) + C*subtotal K (thinMass L) ≤
       A*subtotal K (count L) + D*subtotal K (emptyAt L) + E*subtotal K (lateHole L)) :
    A*4^d + B*census 1 1 (single L) + C*(2^d*Lower.total L thinFee) ≤
      A*(2^d*L.length) + D*holes L + E*census 1 1 (lateHole L) := by
  let f (x : Window d) := A + B*single L x + C*thinMass L x
  let g (x : Window d) := A*count L x + D*emptyAt L x + E*lateHole L x
  suffices census 1 1 f ≤ census 1 1 g by
    simp only [f,g,census_add,census_mul,thin_total,census_count,census_const] at this
    exact this
  apply Nat.le_of_not_lt; intro bad
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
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

theorem clearing (h : Double L) (w : Five L) :
    (1920*4^d + 676*census 1 1 (single L) + 2^d*Lower.total L thinFee ≤
      1920*(2^d*L.length) + 318*holes L + 552*census 1 1 (lateHole L)) ∧
    (5160*4^d + 1748*census 1 1 (single L) + 29*(2^d*Lower.total L thinFee) ≤
      5160*(2^d*L.length) + 856*holes L + 1428*census 1 1 (lateHole L)) := by
  constructor
  · simpa only [Nat.one_mul] using combine h 1920 676 1 318 552 (by decide)
      (fun _ _ _ s => by simpa only [Nat.one_mul] using (rounded h w s).1)
  exact combine h 5160 1748 29 856 1428 (by decide) (fun _ _ _ s => (rounded h w s).2)

private theorem second (h : Double L) (w : Five L) :
    9*census 1 1 (lateHole L) ≤ 11*census 1 1 (single L) := by
  have late_z : census 1 1 (late L) = census 1 1 (lateHole L) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add]
    apply congrArg (census 1 1)
    funext x; unfold lateHole emptyAt occupied; split <;> simp
  have c := census_mono 1 1 (late_single L)
  have b := late_occupied h w
  omega

theorem rates (h : Double L) (w : Five L) :
    (19212*2^d + 11*Lower.total L thinFee < 21120*L.length) ∧
    (51624*2^d + 319*Lower.total L thinFee < 56760*L.length) := by
  have e := clearing h w
  have m := second h w
  have a := compulsory h
  have u := five_balance h w
  have q := (Dispatch.mass h).1
  constructor <;>
    apply Nat.lt_of_mul_lt_mul_left (a:=2^d) <;>
    rw [Nat.mul_add,Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,
      Nat.mul_left_comm (2^d),Nat.mul_left_comm (2^d)] <;>
    omega

theorem uniform (h : Double L) (w : Five L) : 1601 * 2^d < 1760 * L.length := by
  have := (rates h w).1; omega

end Ternary.Active.Refine.Foot.Offset.RG
