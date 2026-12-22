import Ternary.NovaRate
import Ternary.Mint

/-! Free-axis prices for any mixed cover. The incidence refinement
retains the cost of collisions among the projected singleton masks. -/
namespace Ternary.NovaAxis
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteFace KiteCore Active SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2400000
variable {d : Nat} {A M : List (Box (d+1))}

theorem starPrice (h : Mixed A M) (i : Fin (d+1)) :
    2*Kite.risk (singles M i) + 3*(2^d*2^d) ≤
      3*(NovaCover.free A i + 2^d*total M (flag i)) := by
  have p (x : Window d) :
      2*(Kite.shared (singles M i) x * count (singles M i) x)+3 ≤
        3*(NovaCover.mark A (KiteFace.star i x)+count (singles M i) x) := by
    have a := Kite.account h (KiteFace.star i x)
    have b := (NovaCover.range A (KiteFace.star i x)).1
    unfold Kite.shared at a ⊢
    rw [NovaCover.freeCount] at a
    omega
  have t := census_mono 1 1 p
  rw [census_add,census_mul,census_const,census_mul,census_add,census_count,
    show 1+3*1=2*2 by rfl,Nat.mul_pow,←Kite.book,LimeProfile.singles] at t
  exact t

theorem letter (h : Mixed A M) (i : Fin (d+1)) (j : Fin 3) :
    2^d*2^d ≤ NovaCover.weight (singles A i)+2^d*(total M (flag i)+(hue A i j).length) := by
  have u := starPrice h i
  have v := NovaCover.charge (A:=A) (fun t => by have := h t;omega) i j
  rw [Nat.mul_add];omega

theorem refined (h : Mixed A M) (i : Fin (d+1)) :
    2*Kite.risk (singles M i) + 3*(2^d*2^d)+2^d*total A (flag i) ≤
      3*NovaCover.weight (singles A i)+2^d*(3*total M (flag i)+A.length) := by
  have e := NovaCover.lengths A i
  rw [LimeProfile.singles] at e
  obtain ⟨j,t,_⟩ := Nova.profile A.length (total A (flag i)) (fun v => (hue A i v).length)
    (amount A i) (fun v => (restrictList A i v).length)
    (LimeProfile.balance A i) e (classLength A i)
  have u := starPrice h i
  have v := NovaCover.charge (A:=A) (fun t => by have := h t;omega) i j
  have := Nat.mul_le_mul_left (2^d) t
  grind

theorem bound (h : Mixed A M) (i : Fin (d+1)) :
    3*(2^d*2^d)+2^d*total A (flag i) ≤
      3*NovaCover.weight (singles A i)+2^d*(3*total M (flag i)+A.length) := by
  have := refined h i;omega

end Ternary.NovaAxis
