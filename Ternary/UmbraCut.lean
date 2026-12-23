import Ternary.TideAverage

/-! A support cut saves half a unit of normalized pair energy on
every crossing edge. Neither the list nor the cut has a size cap. -/
namespace Ternary.Umbra
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
set_option maxHeartbeats 3900000
variable {d : Nat} {A M : List (Box d)}

def across (g : Box d → Nat) (b c : Box d) :=
  g b*(1-g c)+(1-g b)*g c

theorem crossCount (A : List (Box d)) (g : Box d → Nat) (a : ∀ b, g b ≤ 1) :
    duos A (across g) = total A g*(A.length-total A g) := by
  let h : Box d → Nat := fun b => 1-g b
  have e : total A h + total A g=A.length := by
    rw [←total_plus]
    have t (b) : h b+g b=1 := Nat.sub_add_cancel (a b)
    simp only [t,total_const,Nat.one_mul]
  rw [←e,Nat.add_sub_cancel]
  clear e
  -- count orientations with the singleton occurrence first, then last
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [duos,ih,total_cons,total_cons]
    have u : across g b=(fun c => g b*h c + h b*g c) := rfl
    rw [u,total_plus,total_scale,total_scale]
    have k : g b*h b=0 := by unfold h;have := a b;rcases (show g b=0 ∨ g b=1 by omega) with z|z <;> simp [z]
    grind

theorem savings (i : Fin d) (b c : Box d) :
    2*(jointSize b c*2^span b c)+2^d*across (Sail.tag i) b c ≤ 2*2^d := by
  have le (j : Fin d) : diff (axis b j) (axis c j) +
      (if j=i then across (Sail.tag i) b c else 0) ≤ (if axis b j=axis c j then 0 else 1) := by
    by_cases w : j=i
    · subst j
      simp only [ite_true,across,Sail.tag]
      cases axis b i <;> cases axis c i <;> rename_i x y <;> revert x y <;> decide
    rw [ite_eq_right w,Nat.add_zero]
    cases axis b j <;> cases axis c j <;> rename_i x y <;> revert x y <;> decide
  have ee : sumI (fun j => if j=i then across (Sail.tag i) b c else 0)=across (Sail.tag i) b c := by
    have t := congrArg (fun l => across (Sail.tag i) b c*l) (sumI_delta i)
    rw [←sumI_mul,Nat.mul_one] at t
    refine Eq.trans (congrArg sumI ?_) t
    funext j;split <;> simp_all
  have l := sumI_mono le
  rw [sumI_add,ee] at l
  change span b c + across (Sail.tag i) b c ≤ dist b c at l
  have h : across (Sail.tag i) b c=0 ∨ across (Sail.tag i) b c=1 := by
    unfold across Sail.tag
    cases axis b i <;> cases axis c i <;> rename_i x y <;> revert x y <;> decide
  rcases h with w|w
  · rw [w,Nat.mul_zero];have := Quartz.cap b c;omega
  rw [w] at l ⊢
  have t := Nat.le_trans (Nat.mul_le_mul_right (jointSize b c)
    (Nat.pow_le_pow_right (by decide : 0<2) l)) (pairDiscount b c)
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_comm (2^_) (jointSize b c)] at t;omega

theorem cut (A : List (Box d)) (i : Fin d) :
    let f := total A (Sail.tag i)
    2*energy A+2^d*(f*(A.length-f))+2^d*A.length ≤ 2^d*(A.length*A.length) := by
  have one (b : Box d) : Sail.tag i b ≤ 1 := by
    unfold Sail.tag;cases axis b i <;> rename_i x <;> revert x <;> decide
  have t := duos_le A _ _ (fun b _ c _ => savings i b c)
  rw [duos_add,duos_scale,duos_scale,crossCount _ _ one] at t
  have y := duos_const A (2*2^d)
  rw [Nat.mul_assoc,Nat.mul_assoc 2 (2^d) (A.length*_)] at y
  dsimp only [energy];omega

end Ternary.Umbra
