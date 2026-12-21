import Ternary.AuroraFloor
import Ternary.AuroraCut
import Ternary.AuroraPayClear

namespace Ternary.Aurora
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : Nat} {L : List (Box (n+1))}
variable (L) (s : Selector n)
variable (g : Fin (n+1) → Window (n+1) → Nat)

def saved (A : Bands (n+1)) :=
  census 1 1 fun x => flagged L s x * value A menu x

noncomputable def joined :=
  census 1 1 fun x => max (flagged L s x) (Prism.seen g x)

noncomputable def carryOver :=
  Surge.profit L + 112*census 1 1 (free L) + 48*census 1 1 (Junction.high L) +
  4*census 1 1 (Junction.spare L) + 4*census 1 1 (PrismLow.slack L)

noncomputable def relief (A : Bands (n+1)) :=
  4*saved L s A + 420*census 1 1 (rest L s) + 1080*joined L s g

variable {L g} {A : Bands (n+1)}

/-- All terms are simultaneous. A site certified by several directions
and by several triggers still contributes only once to the union. -/
theorem ledger (h : Double L) (w : Five L) (q : Covers L A)
    (ok : ∀ i x, g i x ≤ Prism.source L i x) :
    720*4^(n+1) + 16*census 1 1 (single L) + 5*carryOver L + relief L s g A ≤
      720*(2^(n+1)*L.length) + 4*census 1 1 (value A menu) + 1080*Prism.chosen g := by
  have a := transfer w q feasible
  have b : saved L s A ≤ census 1 1 (voidFee L A menu) :=
    census_mono 1 1 (uncharged s h A menu)
  have c : joined L s g ≤ census 1 1 (dark L) + Prism.chosen g :=
    Prism.unionWith h ok _ (flagged_le s h)
  have := rest_le s h
  have := Surge.surplus h w
  unfold relief carryOver
  omega

/-- A test using only projected mark floors and the specified triggers.
Neither the inactive-window price nor the heavy count is reused. -/
theorem settle (h : Double L) (w : Five L) (q : Covers L A)
    (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (paid : 4*(billOf A.length menu * 4^(n+1)) + 1024^A.length * (1080*Prism.chosen g) ≤
      1024^A.length * (relief L s g A + 5*carryOver L)) :
    2^(n+1) < L.length := by
  rw [←grid A q.1,Nat.mul_left_comm 4,←Nat.mul_add] at paid
  have p := Nat.le_of_mul_le_mul_left paid (Nat.pow_pos (by decide : 0<1024))
  have := ledger s h w q ok
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+1))
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem twoDense (h : Double L) (w : Five L) (q : Covers L A) (r : A.length ≤ 2)
    (u : 16766945*4^(n+1) ≤ 1048576*(saved L s A +
      105*census 1 1 (rest L s) + 270*census 1 1 (flagged L s))) :
    2^(n+1) < L.length := by
  have a := two w q r
  have b : saved L s A ≤ census 1 1 (voidFee L A menu) :=
    census_mono 1 1 (uncharged s h A menu)
  have := census_mono 1 1 (flagged_le s h)
  have := rest_le s h
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(n+1))
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Aurora
