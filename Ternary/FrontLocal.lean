import Ternary.FrontHarmonic

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

variable {K : Window d → Nat}

theorem pooled_on (cl : ClosedOn L K) (a : Nat → Nat) (f : Schedule d) (k : Nat) (e : Return d)
    (line : ∀ i x, serves L i x → count L x = 0 →
        allAt i (draw L a i) x ≤ allAt i (give L f k e i) x) :
    subtotal K (fun x => sumI fun i => draw L a i x) ≤
      subtotal K (fun x => sumI fun i => give L f k e i x) := by
  have each (i : Fin d) (x : Window d) :
      allAt i (draw L a i) x ≤ allAt i (give L f k e i) x := by
    by_cases s : serves L i x
    · obtain ⟨u,r⟩ := s.2
      simpa only [allAt,put_twice] using line i _ (keep s u) r
    have n (u) : ¬serves L i (put x i u) := fun t =>
      s (by simpa only [put_twice,put_back] using keep t (axis x i))
    simp [draw,allAt,sum4,sum3,vote,n]
  have part (i) : subtotal K (draw L a i) ≤ subtotal K (give L f k e i) :=
    along_closed cl i _ _ (by intro x n; simp [draw,vote,n]) (each i)
  have cv (f : Return d) : subtotal K (fun x => sumI fun i => f i x) =
      sumI fun i => subtotal K (f i) := by
    simp only [subtotal,←sumI_mul]
    exact census_sumI 1 1 (fun i x => K x * f i x)
  rw [cv (draw L a),cv (give L f k e)]
  exact sumI_mono part

theorem point840 (h : Double L) (w : Five L) (x : Window d) :
    9240 + 2904*single L x + 5016*free L x + 5280*surplusMark L x +
      sumI (fun i => give L (pay840 L) 660 (rebate L) i x) ≤
    8580*count L x + 24*load L x + sumI (fun i => draw L ask840 i x) := by
  have cap := Carrier.cap w x
  by_cases z : count L x = 0
  · obtain ⟨i,u⟩ := live_at h z
    have t := (Refine.weight w u).2.1
    rw [take _ z]
    have f (j) : give L (pay840 L) 660 (rebate L) j x = 24*share L j x := by
      by_cases e : OnWeak L j x
      · simp [give,rebate,z,vote,active e]
      simp [give,rebate,z,share,e]
    rw [funext f,sumI_mul]
    have no : single L x = 0 := by simp [single,z]
    have nz : free L x = 0 := by simp [free,show crowd L x ≠ 0 by omega]
    rw [no,nz,z]
    simp only [surplusMark,z,load,ask840]
    rcases (show crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
        crowd L x = 4 ∨ crowd L x = 5 by omega) with t|t|t|t|t <;> rw [t] <;> omega
  rw [out840 z]
  have par : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  have p : 0 < count L x := by omega
  simp only [draw,z,ite_false,sumI_zero]
  unfold free single surplusMark
  rcases (show crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
      crowd L x = 4 ∨ crowd L x = 5 by omega) with t|t|t|t|t|t <;>
    rw [t] <;> simp [p,harm] <;> omega

theorem local36 (h : Double L) (w : Five L) (cl : ClosedOn L K) :
    36*census 1 1 K + 8*subtotal K (single L) + 28*subtotal K (free L) +
      21*subtotal K (surplusMark L) ≤
      36*subtotal K (count L) + subtotal K (over L) + 6*subtotal K (lateHole L) := by
  have b := pooled_on cl _ _ _ _ (fun _ _ s z => line36 h w s z)
  have a := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (point36 h w x))
  simp only [Nat.mul_add,Nat.mul_comm (K _) 36,Nat.mul_left_comm (K _) 8,
    Nat.mul_left_comm (K _) 28,Nat.mul_left_comm (K _) 21,Nat.mul_left_comm (K _) 36,
    Nat.mul_left_comm (K _) 6,census_add,census_mul] at a
  unfold subtotal at *
  dsimp only at b
  omega

theorem local840 (h : Double L) (w : Five L) (cl : ClosedOn L K) :
    9240*census 1 1 K + 2904*subtotal K (single L) + 5016*subtotal K (free L) +
      5280*subtotal K (surplusMark L) ≤
      8580*subtotal K (count L) + 24*subtotal K (load L) := by
  have b := pooled_on cl _ _ _ _ (fun _ _ s z => line840 h w s z)
  have a := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (point840 h w x))
  simp only [Nat.mul_add,Nat.mul_comm (K _) 9240,Nat.mul_left_comm (K _) 2904,
    Nat.mul_left_comm (K _) 5016,Nat.mul_left_comm (K _) 5280,Nat.mul_left_comm (K _) 8580,
    Nat.mul_left_comm (K _) 24,census_add,census_mul] at a
  unfold subtotal at *
  dsimp only at b
  omega

end Ternary.Active.Refine.Foot.Offset.Front
