import Ternary.DualPoint

/-! Sum over arbitrary closed unions. Charge both later-rank transfers
only once, including when their origins lie outside the union. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier Cascade

private theorem sum_dir (f : Fin d → Window d → Nat) :
    subtotal K (fun x => sumI (fun i => f i x)) = sumI (fun i => subtotal K (f i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i c => K c * f i c)


noncomputable def due (L : List (Box d)) (x : Window d) :=
  2160 + 9 * book L x + 11 * (occupied L x * rebate L x)

noncomputable def cash (L : List (Box d)) (x : Window d) :=
  2160 * count L x + 9 * (emptyAt L x * rebate L x)

theorem local_cost (cov : Double L) (w : Five L) (cl : ClosedOn L K) :
    subtotal K (due L) ≤ subtotal K (cash L) + 18 * subtotal K (load L) := by
  have row (i) : subtotal K (owe L i) ≤ subtotal K (income L i) :=
    along_closed cl i _ _ (by intro y p; simp [owe,vote,p]) (line cov w i)
  have a := sumI_mono row
  rw [←sum_dir (owe L),←sum_dir (income L)] at a
  have r (y) : due L y + 18 * sumI (fun i => income L i y) ≤
      cash L y + 18 * load L y + 18 * sumI (fun i => owe L i y) := by
    have := valid cov w y; unfold due cash; omega
  have b := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (r x))
  simp only [Nat.mul_add,Nat.mul_left_comm (K _) 18,census_add,census_mul] at b
  unfold subtotal at *; dsimp only at *; omega

theorem routing (cov : Double L) (w : Five L) :
    9 * census 1 1 (rebate L) ≤ 20 * census 1 1 (fun x => occupied L x * rebate L x) := by
  have a := Refine.late_occupied cov w
  have b := late_occupied cov w
  unfold rebate
  simp only [Nat.mul_add,Nat.mul_left_comm (occupied _ _) 112,
    Nat.mul_left_comm (occupied _ _) 36,census_add,census_mul]
  omega

noncomputable def slack (L : List (Box d)) :=
  20 * census 1 1 (fun x => occupied L x * rebate L x) - 9 * census 1 1 (rebate L)

theorem balance (cov : Double L) (w : Five L) :
    census 1 1 (due L) + 2160*(2^d*L.length) =
      2160 * 4^d + 9*(2^d * total L (feeBox L)) + slack L + census 1 1 (cash L) := by
  have e (x) : occupied L x * rebate L x + emptyAt L x * rebate L x = rebate L x := by
    simp only [occupied,emptyAt]; split <;> simp
  have m := congrArg (census 1 1) (funext e)
  rw [census_add] at m
  have := routing cov w
  unfold due cash
  simp only [census_add,census_mul,census_const,census_count,value,slack,show 1+3*1=4 by rfl]
  omega

def Funded (L : List (Box d)) (K : Window d → Nat) :=
  subtotal (outside K) (due L) ≤ subtotal (outside K) (cash L)

noncomputable def surplus (L : List (Box d)) (K : Window d → Nat) :=
  subtotal (outside K) (cash L) - subtotal (outside K) (due L)

theorem cross (cov : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1)
    (cl : ClosedOn L K) (p : Funded L K) :
    2160 * 4^d + 9*(2^d * total L (feeBox L)) + slack L + surplus L K ≤
      2160*(2^d*L.length) + 18 * subtotal K (load L) := by
  have := local_cost cov w cl
  have := partition bin (due L)
  have := partition bin (cash L)
  have := balance cov w
  unfold Funded at p; unfold surplus; omega

theorem global (cov : Double L) (w : Five L) :
    2160 * 4^d + 9*(2^d * total L (feeBox L)) + slack L ≤
      2160*(2^d*L.length) + 18 * census 1 1 (load L) := by
  have h := local_cost cov w (K:=fun _ => 1) (by intro _ _ _ _; rfl)
  simp only [subtotal,Nat.one_mul] at h
  change census 1 1 (due L) ≤ census 1 1 (cash L) + 18 * census 1 1 (load L) at h
  have := balance cov w; omega

end Ternary.Active.Refine.Foot.Offset.Dual
