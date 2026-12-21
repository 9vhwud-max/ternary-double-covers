import Ternary.CarrierBudget
import Ternary.OuterPayLine

/-! A certificate with no search for needy islands in the hypothesis. -/
namespace Ternary.Active.Refine.Foot.Offset.OuterPay
open Chart Lower Corner Cascade RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

theorem point (h : Double L) (w : Five L) (x : Window d) :
    258 + 80*single L x + 142*free L x + 80*surplusMark L x + sumI (fun i => send L i x) ≤
    240*count L x + sumI (fun i => ask L i x) := by
  have cap := Carrier.cap w x
  by_cases z : count L x = 0
  · obtain ⟨i,p⟩ := live_at h z
    have t := (Refine.weight w p).2.1
    have a : sumI (fun i => ask L i x) = (if crowd L x = 1 then 258 else 129) * crowd L x := by
      simp only [ask,z,ite_true,sumI_mul,crowd]
    rw [a]
    simp only [send,z,ite_true,sumI_zero,free,surplusMark,single]
    repeat' first | omega | split
  have a : sumI (fun i => send L i x) =
      (base (crowd L x) + 32*surplusMark L x) * crowd L x := by
    simp only [send,ite_eq_right z,sumI_mul,crowd]
  have p : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [a]
  have t : crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
      crowd L x = 4 ∨ crowd L x = 5 := by omega
  have pos : 0 < count L x := by omega
  unfold free single surplusMark
  rcases t with t|t|t|t|t|t <;> rw [t] <;> simp [base,pos] <;> omega

private theorem row (cl : ClosedOn L K) (ok : Good L K) (i : Fin d) :
    subtotal K (ask L i) ≤ subtotal K (send L i) := by
  have f (x : Window d) : allAt i (fun y => K y * ask L i y) x ≤
      allAt i (fun y => K y * send L i y) x := by
    by_cases p : serves L i x
    case neg =>
      have e (u) : ¬ serves L i (put x i u) := fun s =>
        p (by simpa only [put_twice,put_back] using keep s (axis x i))
      simp [allAt,sum4,sum3,ask,vote,e]
    by_cases k : K x = 0
    · simp [allAt,sum4,sum3,cl _ _ p,k]
    obtain ⟨v,z⟩ := p.2
    have a := ok _ i (show K (put x i v) ≠ 0 by rw [cl _ _ p];exact k) (keep p v) z
    simpa only [allAt,sum4,sum3,cl _ _ p,put_twice,Nat.mul_add] using Nat.mul_le_mul_left (K x) a
  have t := census_mono 1 1 f; rw [average,average] at t
  unfold subtotal; omega

private theorem sum_dir (f : Fin d → Window d → Nat) :
    subtotal K (fun x => sumI (fun i => f i x)) = sumI (fun i => subtotal K (f i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i x => K x * f i x)

theorem region (h : Double L) (w : Five L) (cl : ClosedOn L K) (ok : Good L K) :
    258*census 1 1 K + 80*subtotal K (single L) + 142*subtotal K (free L) +
      80*subtotal K (surplusMark L) ≤ 240*subtotal K (count L) := by
  have a := sumI_mono (row cl ok)
  rw [←sum_dir (ask L),←sum_dir (send L)] at a
  have t := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (point h w x))
  simp only [Nat.mul_add,Nat.mul_left_comm (K _) 80,Nat.mul_left_comm (K _) 142,
    Nat.mul_left_comm (K _) 240,Nat.mul_comm (K _) 258,census_add,census_mul] at t
  unfold subtotal at *; dsimp only at *; omega

theorem thin (L : List (Box d)) (x : Window d) : thinMass L x ≤ 4*count L x := by
  unfold count thinMass
  rw [←total_scale]
  apply total_le; intro b _
  rw [Nat.mul_comm (oddHit _ _)]; apply Nat.mul_le_mul_right
  unfold thinFee; split <;> (try split) <;> omega

theorem sound (h : Double L) (w : Five L) (cl : ClosedOn L K) (ok : Good L K) :
    ¬ loss L K := by
  have a := region h w cl ok
  have q := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (thin L x))
  simp only [Nat.mul_left_comm (K _) 4,census_mul] at q
  have s := census_mono 1 1 (fun x => show K x * single L x ≤ K x by
    unfold single; split <;> simp)
  unfold loss subtotal at *
  omega

theorem exterior (h : Double L) (w : Five L) (cl : ClosedOn L K) (ok : Good L K)
    (k : K x ≠ 0) : rest L x = 1 := by
  have n : needy L x = 0 := by
    apply Classical.byContradiction; intro m
    obtain ⟨M,a,i,s,b,p⟩ := needy_iff.mp m
    have f (y) (u : Walk L a y) : K y = K a := by
      induction u with
      | here => rfl
      | step _ e v ih => exact (cl _ _ e v).trans ih
    have z : K a ≠ 0 := by rw [←f x (s.connected _ p)];exact k
    apply sound h w s.closed _ b
    intro y j t
    exact ok _ _ (by rw [f y (s.connected _ t)]; exact z)
  simp [rest,Cascade.outside,n]

end Ternary.Active.Refine.Foot.Offset.OuterPay
