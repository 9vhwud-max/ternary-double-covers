import Ternary.FrontRed

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

/-- Remaining bill at a crossing. -/
noncomputable def over (L : List (Box d)) (x : Window d) :=
  if count L x = 2 then
    if crowd L x = 4 then 3*(degree L x + rich L x - 4)
    else if crowd L x = 5 then 2*(degree L x + 3*rich L x - 8)
    else 0
  else 0

noncomputable def owing (L : List (Box d)) := census 1 1 (over L)
noncomputable def highMass (L : List (Box d)) := census 1 1 (surplusMark L)

theorem point36 (h : Double L) (w : Five L) (x : Window d) :
    36 + 8*single L x + 28*free L x + 21*surplusMark L x +
      sumI (fun i => give L (pay36 L) 3 (backing L) i x) ≤
    36*count L x + over L x + 6*lateHole L x + sumI (fun i => draw L ask36 i x) := by
  have cap := Carrier.cap w x
  by_cases z : count L x = 0
  · obtain ⟨i,u⟩ := live_at h z
    have t := (Refine.weight w u).2.1
    rw [take _ z]
    simp only [give,backing,z,ite_true,sumI_mul,show sumI (vote L x) = crowd L x by rfl,lateHole,emptyAt,
      Nat.one_mul,single,free,over,surplusMark,ask36]
    by_cases k : crowd L x = 1
    · simp [k,Nat.add_comm]
    simp [k,show crowd L x ≠ 0 by omega]
    split <;> omega
  rw [out36 z]
  have par : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  have m : 2 ≤ count L x := by omega
  have hh : count L x ≠ 2 → degree L x = 0 := fun q => cool h (by omega)
  have := subset L x
  have p : 0 < count L x := by omega
  simp only [draw,z,ite_false,sumI_zero,lateHole,emptyAt,Nat.zero_mul]
  unfold over free single surplusMark
  rcases (show crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
      crowd L x = 4 ∨ crowd L x = 5 by omega) with t|t|t|t|t|t <;>
    rw [t] <;> simp [p,tariff,step,rise] <;> (try split) <;> omega

theorem balance (h : Double L) (w : Five L) :
    180*4^d + 4*census 1 1 (single L) + 140*census 1 1 (free L) + 105*highMass L ≤
      180*(2^d*L.length) + 5*owing L := by
  have b := pool L _ _ _ _ (fun _ _ s z => line36 h w s z)
  have a := census_mono 1 1 (point36 h w)
  simp only [census_add,census_mul,census_const,census_count,show 1+3*1=4 by rfl] at a
  have e : census 1 1 (late L) = census 1 1 (lateHole L) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add];apply congrArg (census 1 1)
    funext x; unfold lateHole emptyAt occupied; split <;> simp
  have := Peak.late_price h w
  have := census_mono 1 1 (late_single L)
  unfold highMass owing; omega

theorem compensated (h : Double L) (w : Five L) {C : List (Dual.Pair d)}
    (idx : Free.Index L C)
    (cheap : owing L ≤ 28*census 1 1 (free L) + 21*highMass L) :
    2 * total C (Free.volume L) < Free.credit L C ∧ 2^d < L.length := by
  have := balance h w
  have := Free.conservation h idx
  have := compulsory h
  constructor
  · omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem no_cross (h : Double L) (w : Five L)
    (avoid : ∀ x, count L x = 2 → 4 ≤ crowd L x → 0 < rich L x → degree L x ≤ 2) :
    2^d < L.length := by
  have eq (x : Window d) : over L x = 0 := by
    have := limited L x;have := subset L x
    unfold over;split
    · rename_i m
      by_cases a : 4 ≤ crowd L x ∧ 0 < rich L x
      · have := avoid x m a.1 a.2
        split <;> (try split) <;> omega
      split <;> (try split) <;> omega
    rfl
  obtain ⟨_,q⟩ := Free.list_exists L
  exact (compensated h w (Free.listed q) (by simp [owing,funext eq,census_const])).2

end Ternary.Active.Refine.Foot.Offset.Front
