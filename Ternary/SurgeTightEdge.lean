import Ternary.PrismTightFinal
namespace Ternary.Active.Refine.Foot.Offset.SurgeT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem edge (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L)=0)
    (tight : 12*subtotal K (occupied L) ≤ 10*subtotal K (emptyAt L)+8) :
    subtotal K (emptyAt L) ≠ 262 := by
  intro z
  let Z := subtotal K (emptyAt L)
  obtain ⟨cnt,v⟩ := adjusted h w s m
  have lim : 12*Z ≤ sumI (fun j => sumI (meet L K j)) + 8 := by unfold Z;omega
  let D (j) := 12*lines L K j - sumI (meet L K j)
  have row (j) : D j + sumI (meet L K j) = 12*lines L K j := by
    apply Nat.sub_add_cancel
    have t := sumI_mono (RingTight.cap s m j)
    rw [sumI_add,sumI_mul,sumI_mul,sumI_delta] at t
    have := Nat.mul_le_mul_left (2*lines L K j) (w i)
    omega
  have q := congrArg sumI (funext row)
  rw [sumI_add,sumI_mul,cnt] at q
  have short : sumI D ≤ 8 := by unfold Z at lim;omega
  have each (j) : 6*lines L K j ≤ 312*component L i j + D j := by
    by_cases e : component L i j=0
    · have z (x) : holeAt L K j x=0 := by
        apply Classical.byContradiction;intro a
        obtain ⟨n,_,g⟩ := in_hole a
        have r := (fixed_outside s.direction (s.connected _ n)).2 j g
        have : component L i j=1 := ite_eq_left (same_component r.symm)
        omega
      simp [lines,funext z,census_const]
    have c : component L i j=1 := by unfold component at e ⊢;split <;> grind
    have y (k) : meet L K j k ≤ 2*lines L K k + 2*lines L K j * (if k=j then 1 else 0) := by
      by_cases b : k=j
      · subst k;simpa [c] using RingTight.cap s m j j
      have t := RingTight.cap s m k j
      rw [c,ite_eq_right (Ne.symm b),Nat.mul_one,Nat.mul_zero,Nat.add_zero,
        ←show meet L K j k=meet L K k j from opposite h s _ _] at t
      omega
    have y0 := sumI_mono y
    rw [sumI_add,sumI_mul,cnt,sumI_mul,sumI_delta] at y0
    rw [c,Nat.mul_one]
    have := sumI_ge D j
    have := row j
    unfold Z at *
    by_cases l : lines L K j ≤ 52 <;> omega
  have e := sumI_mono each
  rw [sumI_mul,cnt,sumI_add,sumI_mul] at e
  have := w i
  omega

end Ternary.Active.Refine.Foot.Offset.SurgeT
