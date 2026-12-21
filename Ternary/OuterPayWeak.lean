import Ternary.OuterPayEnergy

/-! The uncertified part must occupy a definite proportion of both
the window space and the actual marks, with no chosen surcharge. -/
namespace Ternary.Active.Refine.Foot.Offset.OuterPay
open Chart Lower Corner Cascade RG SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

def Weak (L : List (Box d)) (i : Fin d) (x : Window d) :=
  serves L i x ∧ count L x = 0 ∧ allAt i (send L i) x < allAt i (ask L i) x

theorem shape (h : Double L) (u : Weak L i x) :
    crowd L x = 1 ∧ allAt i (count L) x = 6 ∧ 10 ≤ allAt i (crowd L) x ∧
      4 ≤ sumI (component L i) := by
  have no : ¬(crowd L x ≠ 1 ∨ 10 ≤ allAt i (count L) x ∨ allAt i (crowd L) x ≤ 9) :=
    fun p => Nat.not_le_of_lt u.2.2 (sufficient h u.1 u.2.1 p)
  have t := Corner.line_mod h x i
  rw [u.1.1.1] at t
  have := odd_line_mass h x i u.1.1.1
  have m : ¬sumI (component L i) ≤ 3 := fun p =>
    Nat.not_le_of_lt u.2.2 (narrow h u.1 u.2.1 p)
  omega

noncomputable def safe (L : List (Box d)) (x : Window d) :=
  if ∃ i a, Weak L i a ∧ Walk L a x then 0 else 1

noncomputable def weakSet (L : List (Box d)) := Cascade.outside (safe L)

theorem witness : weakSet L x ≠ 0 ↔ ∃ i a, Weak L i a ∧ Walk L a x := by
  simp [weakSet,Cascade.outside,safe]; split <;> simp_all <;> assumption

theorem safe_bin (L : List (Box d)) (x : Window d) : safe L x ≤ 1 := by
  unfold safe; split <;> omega

theorem safe_closed (L : List (Box d)) : ClosedOn L (safe L) := by
  intro y j s v
  have eq : (∃ i a, Weak L i a ∧ Walk L a (put y j v)) ↔
      ∃ i a, Weak L i a ∧ Walk L a y := by
    constructor
    · rintro ⟨i,a,u,p⟩
      refine ⟨i,a,u,?_⟩
      simpa only [put_twice,put_back] using Walk.step p (keep s v) (axis y j)
    rintro ⟨i,a,u,p⟩; exact ⟨i,a,u,Walk.step p s v⟩
  simp only [safe,eq]

theorem safe_good (L : List (Box d)) : Good L (safe L) := by
  intro y i u s z; apply Nat.le_of_not_lt; intro t
  exact u (ite_eq_left ⟨i,y,⟨s,z,t⟩,Walk.here⟩)

theorem idle_safe (L : List (Box d)) (x : Window d) : safe L x * free L x = free L x := by
  unfold free; split
  · rename_i e
    have z : safe L x = 1 := by
      apply ite_eq_right; rintro ⟨i,a,u,p⟩
      obtain ⟨j,q⟩ : ∃ j, serves L j x := by
        cases p with
        | here => exact ⟨i,u.1⟩
        | step _ s v => exact ⟨_,keep s v⟩
      have := sumI_ge (vote L x) j
      rw [vote,ite_eq_left q] at this
      exact Nat.not_le_of_lt (show crowd L x < 1 by omega) this
    simp [z]
  simp

theorem threshold (h : Double L) (w : Five L) :
    33*census 1 1 (safe L) + 142*census 1 1 (free L) +
      80*subtotal (safe L) (surplusMark L) ≤ balance L ∧
    6600*subtotal (safe L) (count L) + 31950*census 1 1 (free L) +
      18000*subtotal (safe L) (surplusMark L) ≤ 258*balance L := by
  have a := lower h w (safe_closed L) (safe_good L) (safe_bin L)
  rw [show subtotal (safe L) (free L) = census 1 1 (free L) by
    simp only [subtotal,idle_safe]] at a
  have b := retained h w (safe_closed L) (safe_good L) (safe_bin L)
  have c := census_mono 1 1 (fun y => Nat.mul_le_mul_left (safe L y)
    (show 2 * single L y ≤ count L y by
      have u : count L y % 4 + 2*carry L y = 2 := carry_formula h y
      unfold single; split <;> omega))
  simp only [Nat.mul_left_comm (safe L _) 2,census_mul] at c
  change 2*subtotal (safe L) (single L) ≤ subtotal (safe L) (count L) at c
  omega

theorem scarce (h : Double L) (w : Five L) (sm : L.length ≤ 2^d) :
    10*4^d + 255*(2^d*(2^d-L.length)) + 142*census 1 1 (free L) +
      80*subtotal (safe L) (surplusMark L) < 33*census 1 1 (weakSet L) ∧
    111*4^d + 9865*(2^d*(2^d-L.length)) + 5325*census 1 1 (free L) +
      3000*subtotal (safe L) (surplusMark L) < 1100*subtotal (weakSet L) (count L) := by
  obtain ⟨u,v⟩ := threshold h w
  have e := High.conserved h w
  have c := partition (safe_bin L) (count L)
  rw [census_count] at c
  have f := partition (safe_bin L) (fun _ => 1)
  simp only [subtotal,Nat.mul_one,census_const,Nat.one_mul] at f
  change census 1 1 (safe L) + census 1 1 (weakSet L) = 4^d at f
  have a := Nat.mul_le_mul_left (2^d) sm
  rw [←Nat.mul_pow,show 2*2=4 by decide] at a
  rw [Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by decide]
  unfold balance weakSet at *
  omega

end Ternary.Active.Refine.Foot.Offset.OuterPay
