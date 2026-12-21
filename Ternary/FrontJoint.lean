import Ternary.FrontLocal

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

variable {K : Window d → Nat}

theorem mass840 (h : Double L) (w : Five L) :
    9240*4^d + 2904*census 1 1 (single L) + 5016*census 1 1 (free L) + 5280*highMass L ≤
      8580*(2^d*L.length) + 24*census 1 1 (load L) := by
  have b := pool L _ _ _ _ (fun _ _ s z => line840 h w s z)
  have a := census_mono 1 1 (point840 h w)
  simp only [census_add,census_mul,census_const,census_count,show 1+3*1=4 by rfl] at a
  unfold highMass;omega

theorem necessary (h : Double L) (w : Five L) (m : L.length ≤ 2^d) :
    11*4^d + 143*(2^d*(2^d-L.length)) + 88*highMass L <
      24*census 1 1 (near L) ∧ census 1 1 (near L) ≤ census 1 1 (weakSet L) := by
  have := mass840 h w
  have := compulsory h
  have t := census_mono 1 1 (fun x => (bound w x).1)
  rw [census_mul] at t
  have g := Nat.mul_le_mul_left (2^d) m
  rw [←Nat.mul_pow,show 2*2=4 by rfl] at g
  rw [Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by rfl]
  exact ⟨by omega,census_mono 1 1 (fun x => (bound w x).2)⟩

theorem cutoff (h : Double L) (w : Five L)
    (small : 24*census 1 1 (near L) ≤ 11*4^d + 88*highMass L) :
    2^d < L.length := by
  apply Nat.lt_of_not_ge; intro m
  have := necessary h w m; omega

theorem second (h : Double L) (w : Five L) :
    5*census 1 1 (lateHole L) ≤ 6*census 1 1 (single L) := by
  have e : census 1 1 (late L) = census 1 1 (lateHole L) +
      census 1 1 (fun x => occupied L x * late L x) := by
    rw [←census_add];apply congrArg (census 1 1)
    funext x; unfold lateHole emptyAt occupied; split <;> simp
  have := Peak.late_price h w
  have := census_mono 1 1 (late_single L)
  omega

/-- The two certificates can be used on different islands, even when
the second-rank terms are paid across their boundary. -/
theorem joint (h : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K) :
    25740*4^d + 572*census 1 1 (single L) + 15048*census 1 1 (free L) +
      15015*highMass L + 1980*census 1 1 K ≤
    25740*(2^d*L.length) + 715*subtotal (Cascade.outside K) (over L) +
      72*subtotal K (load L) := by
  have oc : ClosedOn L (Cascade.outside K) := by
    intro x i s v;unfold Cascade.outside;rw [cl x i s]
  have a := local36 h w oc
  have b := local840 h w cl
  have c := second h w
  have n := partition bin (count L)
  rw [census_count] at n
  have u := partition bin (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const,Nat.one_mul] at u
  change census 1 1 K + census 1 1 (Cascade.outside K) = 4^d at u
  have := partition bin (surplusMark L)
  have := partition bin (single L)
  have := partition bin (free L)
  have := partition bin (lateHole L)
  unfold highMass
  omega

theorem clearing (h : Double L) (w : Five L) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K)
    {C : List (Dual.Pair d)} (idx : Free.Index L C)
    (cheap : 715*subtotal (Cascade.outside K) (over L) + 72*subtotal K (load L) ≤
      1980*census 1 1 K + 15015*highMass L + 15048*census 1 1 (free L)) :
    2 * total C (Free.volume L) < Free.credit L C ∧ 2^d < L.length := by
  have := joint h w bin cl
  have := Free.conservation h idx
  have := compulsory h
  constructor
  · omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Active.Refine.Foot.Offset.Front
