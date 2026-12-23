import Ternary.YarrowData

/-! Charge the first three ranks, with no restriction on size. -/
namespace Ternary.Yarrow
open Lower Chart Joint Xylem
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

theorem sum4 (L : List (Box 4)) (f : Nat → Nat) :
    total L (fun b => f (pairs b)) =
    f 0*C L 0 + f 1*C L 1 + f 2*C L 2 + f 3*C L 3 + f 4*C L 4 := by
  unfold C
  simp only [← total_scale, ← total_plus]
  apply congrArg (total L)
  funext b
  have := pairs_le b
  have hx : pairs b = 0 ∨ pairs b = 1 ∨ pairs b = 2 ∨
      pairs b = 3 ∨ pairs b = 4 := by omega
  rcases hx with e|e|e|e|e <;> simp [e]

theorem layers4 {L : List (Box 4)} (h : Double L) :
    6 ≤ 3*C L 0 + 2*C L 1 ∧
    12 ≤ 2*C L 0 + 2*C L 1 + 1*C L 2 := by
  have test (f : List Nat) : allWeight 4 (fun t => 50400*coeff f t) 0 ≤
      total L (fun b => Step.budget 4 (coeff f) (pairs b)) := Step.layer (coeff f) h
  simp only [sum4 L (Step.budget 4 _)] at test
  refine ⟨?_,?_⟩
  · have hh : 50400 ≤ 25200*C L 0 + 16800*C L 1 + 0*C L 2 + 0*C L 3 + 0*C L 4 :=
      test [0,0,0,0,1]
    omega
  · have hh : 604800 ≤ 100800*C L 0 + 100800*C L 1 + 50400*C L 2 + 0*C L 3 + 0*C L 4 :=
      test [0,0,0,1]
    omega

theorem no24 {L : List (Box 4)} (h : Double L) (ha : C L 0 = 2) (hb : C L 1 = 4) :
    C L 2 ≠ 0 := by
  intro hc
  have paired (i j : Fin 4) : Xij L i j = 0 := by
    have p := sumI_ge (Xij L i) j
    have q := sumI_ge (fun k => sumI (Xij L k)) i
    rw [sum_Xij,hc] at q
    omega
  have one (i : Fin 4) : 1 ≤ Xi L i := by
    have p := sumI_mono (fun j => show 3*Wren.tariff L i j ≤ Xi L j by
      simp only [Wren.tariff,Wren.room,paired]
      split
      · omega
      · split <;> omega)
    rw [sumI_mul,sum_Xi,hb] at p
    have := Wren.row_price h i
    omega
  have all (i : Fin 4) : Xi L i = 1 := by
    have p := sum_Xi L
    have p0 := one 0
    have p1 := one 1
    have p2 := one 2
    have p3 := one 3
    change Xi L 0+(Xi L 1+(Xi L 2+(Xi L 3+0))) = C L 1 at p
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> omega
  have f : Wren.tariff L 0 = fun _ => 0 := by
    funext j
    simp [Wren.tariff,Wren.room,all,paired]
  have u := Wren.row_price h 0
  rw [f,sumI_zero,all,ha] at u
  omega

def fee4 (k : Nat) : Nat := [7,6,4,0,0].getD k 0

theorem first_three {L : List (Box 4)} (h : Double L) :
    46 ≤ 7*C L 0+6*C L 1+4*C L 2 := by
  have eq := Chart.volume h
  rw [sum4 L (fun k => 2^k)] at eq
  change 1*C L 0+2*C L 1+4*C L 2+8*C L 3+16*C L 4 = 162 at eq
  obtain ⟨p,q⟩ := layers4 h
  obtain ⟨u,v,w⟩ := sparse h (by decide)
  have z : C L 0 = 0 ∨ C L 0 = 2 ∨ C L 0 = 4 ∨ 6 ≤ C L 0 := by omega
  rcases z with z|z|z|z
  · have b : C L 1 = 3 ∨ C L 1 = 5 ∨ C L 1 = 7 ∨ 9 ≤ C L 1 := by omega
    rcases b with b|b|b|b
    · have := u z b; omega
    · have := v z b; omega
    · have := w z b; omega
    · omega
  · have b : C L 1 = 0 ∨ C L 1 = 2 ∨ C L 1 = 4 ∨ 6 ≤ C L 1 := by omega
    rcases b with b|b|b|b
    · omega
    · omega
    · have := no24 h z b; omega
    · omega
  · omega
  · omega

theorem lift_three {L : List (Box 5)} (h : Double L) :
    690 ≤ 35*C L 0+38*C L 1+36*C L 2+24*C L 3 := by
  have lo (A : List (Box 4)) (ha : Double A) :
      46 ≤ total A (fun b => fee4 (pairs b)) := by
    rw [sum4]
    change 46 ≤ 7*C A 0+6*C A 1+4*C A 2+0*C A 3+0*C A 4
    simpa only [Nat.zero_mul,Nat.add_zero] using first_three ha
  have e := lift_cost fee4 46 lo L h
  rw [sum5 L (fun k => (5-k)*fee4 k+2*k*fee4 (k-1))] at e
  change 690 ≤ 35*C L 0+38*C L 1+36*C L 2+24*C L 3+0*C L 4+0*C L 5 at e
  simpa only [Nat.zero_mul,Nat.add_zero] using e

end Ternary.Yarrow
