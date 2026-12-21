import Ternary.VaultMulti
import Ternary.Adapt

/-! Keep the exact pointwise credit before charging the 245 bridge arms. -/
namespace Ternary.PrismLow
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Junction
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable (L : List (Box d))

noncomputable def left (x : Window d) :=
  36 + 8*single L x + 28*free L x + 21*residue L x + 54*dark L x +
    12*Junction.high L x + Junction.spare L x +
    sumI (fun i => give L (Junction.net L) 3 (backing L) i x)

noncomputable def right (x : Window d) :=
  36*count L x + Junction.bill L x + 6*lateHole L x +
    sumI (fun i => Junction.demand L i x)

noncomputable def slack (x : Window d) := right L x - left L x

variable {L}

theorem slack_bound (h : Double L) (w : Five L) :
    180*4^d + 4*census 1 1 (single L) + 140*census 1 1 (free L) +
      105*census 1 1 (residue L) + 270*census 1 1 (dark L) +
      60*census 1 1 (Junction.high L) + 5*census 1 1 (Junction.spare L) +
      5*census 1 1 (slack L) ≤
    180*(2^d*L.length) + 5*census 1 1 (Junction.bill L) := by
  have b := Junction.pooled h w (K:=fun _ => 1) (by intro x i s u; rfl)
  simp only [subtotal,Nat.one_mul] at b
  have e (x) : left L x + slack L x = right L x := Nat.add_sub_of_le (Purse.point h w x)
  have a := congrArg (census 1 1) (funext e)
  change census 1 1 (fun x => left L x + slack L x) = census 1 1 (fun x => right L x) at a
  simp only [left,right,census_add,census_mul,census_const,census_count,
    show 1+3*1=4 by rfl] at a
  have := second h w
  omega

theorem positive_credit (p : count L x ≠ 0) :
    36*count L x ≤ 36 + 8*single L x + 28*free L x + 21*residue L x +
      54*dark L x + tariff (crowd L x) * crowd L x + step (crowd L x) * degree L x +
      rise (crowd L x) * rich L x + 3 * surplusMark L x * crowd L x + slack L x := by
  have e := out36 p
  rw [←Junction.audit] at e
  have g : Junction.high L x = 0 := by simp [Junction.high,p]
  unfold slack left right
  rw [g]
  unfold Junction.bill Junction.spare
  omega

theorem four_credit (p : count L x = 2) (q : crowd L x = 4) :
    12 ≤ 3*(degree L x + rich L x) + slack L x := by
  have a := positive_credit (by omega : count L x ≠ 0)
  simp [single,free,dark,residue,surplusMark,p,q,Front.tariff,step,rise] at a
  omega

theorem five_credit (p : count L x = 2) (q : crowd L x = 5) :
    16 ≤ 2*degree L x + 6*rich L x + slack L x := by
  have a := positive_credit (by omega : count L x ≠ 0)
  simp [single,free,dark,residue,surplusMark,p,q,Front.tariff,step,rise] at a
  omega

theorem heavy_credit (h : Double L) (w : Five L) (p : 4 ≤ count L x) :
    (crowd L x ≠ 3 → 4 ≤ slack L x) ∧
    (crowd L x = 3 → 6*count L x ≤ slack L x + 24) := by
  have a := positive_credit (by omega : count L x ≠ 0)
  have c := cool h (by omega : 2 < count L x)
  have m : rich L x = 0 := by have := subset L x;omega
  have b := Carrier.cap w x
  have u : 0 < count L x := by omega
  rcases (show crowd L x = 0 ∨ crowd L x = 1 ∨ crowd L x = 2 ∨ crowd L x = 3 ∨
      crowd L x = 4 ∨ crowd L x = 5 by omega) with q|q|q|q|q|q <;>
    simp [q,single,free,residue,dark,surplusMark,Front.tariff,step,rise,p,u,c,m] at a <;> omega

end Ternary.PrismLow
