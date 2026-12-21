import Ternary.JunctionPool

namespace Ternary.Active.Refine.Foot.Offset.Front.Junction
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
  {K : Window d → Nat}

noncomputable def returned (L : List (Box d)) (x : Window d) :=
  if count L x = 0 then 0 else sumI fun i => discount L i x (crowd L x) * vote L x i

noncomputable def bill (L : List (Box d)) (x : Window d) := over L x - returned L x

noncomputable def spare (L : List (Box d)) (x : Window d) := returned L x - over L x

theorem audit (L : List (Box d)) (x : Window d) :
    (sumI fun i => give L (net L) 3 (backing L) i x) + returned L x =
    sumI fun i => give L (pay36 L) 3 (backing L) i x := by
  unfold returned
  split
  · rename_i z; simp [give,z]
  rw [←sumI_add]
  apply congrArg sumI;funext i
  rename_i m
  simp only [give,m,ite_false,←Nat.add_mul,Nat.add_right_comm _ (3*surplusMark L x),
    splitFee]

theorem point (h : Double L) (w : Five L) (x : Window d) :
    36 + 8*single L x + 28*free L x + 21*surplusMark L x + 12*high L x + spare L x +
      sumI (fun i => give L (net L) 3 (backing L) i x) ≤
    36*count L x + bill L x + 6*lateHole L x + sumI (fun i => demand L i x) := by
  have e := point36 h w x
  rw [←audit] at e
  have := lower L x
  unfold bill spare
  omega

theorem localNet (h : Double L) (w : Five L) (cl : ClosedOn L K) :
    36*census 1 1 K + 8*subtotal K (single L) + 28*subtotal K (free L) +
      21*subtotal K (surplusMark L) + 12*subtotal K (high L) + subtotal K (spare L) ≤
      36*subtotal K (count L) + subtotal K (bill L) + 6*subtotal K (lateHole L) := by
  have b := pooled h w cl
  have a := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (point h w x))
  simp only [Nat.mul_add,Nat.mul_comm (K _) 36,Nat.mul_left_comm (K _) 8,
    Nat.mul_left_comm (K _) 28,Nat.mul_left_comm (K _) 21,Nat.mul_left_comm (K _) 36,
    Nat.mul_left_comm (K _) 6,Nat.mul_left_comm (K _) 12,census_add,census_mul] at a
  unfold subtotal at *
  dsimp only at b
  omega

theorem below (L : List (Box d)) (K : Window d → Nat) :
    subtotal K (bill L) ≤ subtotal K (over L) := by
  apply census_mono;intro x
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem cleared (h : Double L) (w : Five L) (cl : ClosedOn L K)
    (low : subtotal K (over L) ≤ 12*subtotal K (high L)) :
    180*census 1 1 K + 40*subtotal K (single L) + 105*subtotal K (surplusMark L) ≤
      180*subtotal K (count L) + 30*subtotal K (lateHole L) := by
  have := localNet h w cl
  have := below L K; omega

theorem global (h : Double L) (w : Five L) :
    180*4^d + 4*census 1 1 (single L) + 140*census 1 1 (free L) + 105*highMass L +
      60*census 1 1 (high L) + 5*census 1 1 (spare L) ≤
    180*(2^d*L.length) + 5*census 1 1 (bill L) := by
  have a := localNet h w (K:=fun _ => 1) (by intro x i s u; rfl)
  have one (f : Window d → Nat) : subtotal (fun _ => 1) f = census 1 1 f := by
    unfold subtotal; simp only [Nat.one_mul]
  simp only [one,census_count,census_const,show 1+3*1=4 by rfl,Nat.one_mul] at a
  have := second h w; unfold highMass; omega

theorem paid (h : Double L) (w : Five L)
    {C : List (Dual.Pair d)} (idx : Free.Index L C)
    (cheap : census 1 1 (bill L) ≤ 28*census 1 1 (free L) + 21*highMass L +
      12*census 1 1 (high L) + census 1 1 (spare L)) :
    2 * total C (Free.volume L) < Free.credit L C ∧ 2^d < L.length := by
  have := global h w
  have := Free.conservation h idx
  have := compulsory h
  constructor
  · omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Active.Refine.Foot.Offset.Front.Junction
