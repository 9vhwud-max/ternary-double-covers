import Ternary.OuterPayBox
import Ternary.GrowFinal

/-! Apply the ordinary-row rates to the weak closure itself. -/
namespace Ternary.Active.Refine.Foot.Offset.Fuse
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)}

noncomputable def reward (L : List (Box d)) :=
  142*census 1 1 (free L) + 80*subtotal (safe L) (surplusMark L)

theorem rates (h : Double L) (w : Five L) :
    2754*census 1 1 (weakSet L) < 3027*subtotal (weakSet L) (count L) +
      1176*subtotal (safe L) (single L) ∧
    806*census 1 1 (weakSet L) < 886*subtotal (weakSet L) (count L) +
      294*subtotal (safe L) (single L) := by
  have b (x) : weakSet L x ≤ 1 := Nat.sub_le _ _
  have c : ClosedOn L (weakSet L) := by
    intro x i s v
    simp only [weakSet,Cascade.outside,safe_closed L x i s v]
  have r := Grow.exterior h w b c
  have inv : Cascade.outside (weakSet L) = safe L := by
    funext x; have := safe_bin L x
    unfold weakSet Cascade.outside; omega
  dsimp only at r
  rw [inv] at r
  have q := partition (safe_bin L) (count L)
  rw [census_count] at q
  have a := partition (safe_bin L) (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const,Nat.one_mul] at a
  change census 1 1 (safe L) + census 1 1 (weakSet L) = 4^d at a
  unfold weakSet at *
  omega

theorem singles (h : Double L) (w : Five L) {K : Window d → Nat} (cl : ClosedOn L K) :
    3*census 1 1 K + 4*subtotal K (single L) + 4*subtotal K (surplusMark L) ≤
      4*subtotal K (count L) := by
  have row (i : Fin d) : subtotal K (fun x => 4*emptyAt L x*vote L x i) ≤
      subtotal K (fun x => vote L x i) := by
    apply along_closed cl i
    · intro x e; simp [vote,e]
    intro x
    by_cases e : serves L i x
    · have := odd_unique h i x e.1.1
      simp only [allAt,sum4,sum3,vote,keep e,ite_true,Nat.mul_one] at this ⊢
      omega
    have a (v) : ¬ serves L i (put x i v) := fun m =>
      e (by simpa only [put_twice,put_back] using keep m (axis x i))
    simp [allAt,sum4,sum3,vote,a]
  have t := sumI_mono row
  simp only [subtotal,←census_sumI,sumI_mul] at t
  have p (x) : 3 + 4*single L x + 4*surplusMark L x + crowd L x ≤
      4*count L x + 4*emptyAt L x*crowd L x := by
    by_cases z : count L x = 0
    · obtain ⟨i,e⟩ := live_at h z
      have := (Refine.weight w e).2.1
      simp [z,single,surplusMark,emptyAt]; omega
    have := Carrier.cap w x
    have : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    simp only [single,surplusMark,emptyAt,ite_eq_right z]
    split <;> omega
  have b := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (p x))
  simp only [Nat.mul_add,Nat.mul_left_comm (K _) 4,Nat.mul_comm (K _) 3,
    census_add,census_mul] at b
  unfold subtotal crowd at *
  omega

theorem combined (h : Double L) (w : Five L) (sm : L.length ≤ 2^d) :
    539*(18*4^d + 240*(2^d*(2^d-L.length)) + reward L) <
      21382*census 1 1 (weakSet L) ∧
    15392*4^d + 303784*(2^d*(2^d-L.length)) + 1171*reward L +
      22744*subtotal (safe L) (surplusMark L) <
      47072*subtotal (weakSet L) (count L) := by
  have t := rates h w
  have a := region h w (safe_closed L) (safe_good L)
  rw [show subtotal (safe L) (free L) = census 1 1 (free L) by
    simp only [subtotal,idle_safe]] at a
  have c := singles h w (safe_closed L)
  have u := partition (safe_bin L) (count L)
  rw [census_count] at u
  have f := partition (safe_bin L) (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const,Nat.one_mul] at f
  change census 1 1 (safe L) + census 1 1 (weakSet L) = 4^d at f
  have v := Nat.mul_le_mul_left (2^d) sm
  rw [←Nat.mul_pow,show 2*2=4 by decide] at v
  rw [Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by decide]
  unfold reward weakSet at *
  omega

theorem required (h : Double L) (w : Five L) (sm : L.length ≤ 2^d) :
    30784*2^d + 607568*(2^d-L.length) < 47072*total L (slots L) := by
  have q := total_le L _ _ (fun b _ => capacity L b)
  unfold subtotal at q
  rw [total_scale,total_scale,←census_total 1 1 L (fun x b => weakSet L x * oddHit x b)] at q
  simp only [total_scale] at q
  have t := (combined h w sm).2
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 30784,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_left_comm (2^d) 607568,Nat.mul_left_comm (2^d) 47072]
  unfold subtotal count at t;omega

theorem clearing (h : Double L) (w : Five L)
    (cheap : 21382*census 1 1 (weakSet L) ≤ 539*(18*4^d + reward L) ∨
      47072*total L (slots L) ≤ 30784*2^d) :
    2^d < L.length := by
  apply Nat.lt_of_not_ge; intro sm
  have := (combined h w sm).1
  have := required h w sm
  omega

theorem nine {L : List (Box 9)} (h : Double L) (w : Five L) (sm : L.length < 512) :
    122045 ≤ census 1 1 (weakSet L) ∧ 89023 ≤ subtotal (weakSet L) (count L) ∧
      348 ≤ total L (slots L) := by
  have e : L.length ≤ 2^9 := by omega
  have := combined h w e
  have := required h w e
  omega

end Ternary.Active.Refine.Foot.Offset.Fuse
