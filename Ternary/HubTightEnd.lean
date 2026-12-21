import Ternary.HubTightFive
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


private theorem bounds {Z E J S B G q : Nat}
    (lo : 10 ≤ E)
    (both : 20*Z ≤ 5832 + 13*E + 120*J)
    (t : 24*S + 12*J + E ≤ 10*q)
    (u : 240*S + 300*G + 50*B ≤ 50*q + 7*E)
    (nogap : S=1 → E<20 → J=0 → B=0 → q≠4)
    (eq : 2*Z + 576*S + 129*G = 260*q + 220*B) : q≤2 := by
  have a : 300*G+408*S+84*J+50*B ≤ 120*q := by omega
  apply Nat.le_of_not_lt; intro bad
  have low : 977*q + 1100*B ≤ 2916+1847*S := by
    have b0 : 10*Z + 2880*S + 645*G ≤ 2916 + 323*q + 1847*S := by clear eq nogap;omega
    rw [show 10*Z + 2880*S + 645*G = 5*(2*Z + 576*S + 129*G) by clear eq nogap;omega,eq] at b0
    clear eq nogap;omega
  clear eq both
  have small : q≤6 := by clear nogap;omega
  have lim : S≤1 := by clear nogap;omega
  have one : S=1 := by clear nogap;omega
  have four : q=4 := by clear nogap;omega
  exact nogap one (by omega) (by omega) (by omega) four

/-- Equality in the new island rate forces both obstruction tests
simultaneously on one island. -/
theorem saturated (h : Double L) (w : Five L) (s : Island L K a i)
    (eq : 1302*census 1 1 K + 576*subtotal K (single L) =
      1431*subtotal K (count L) + 480*subtotal K (lateHole L)) :
    subtotal K (multiple L) = 0 ∧ subtotal K (single L) = 0 ∧
      subtotal K (spare L) ≤ 20 ∧ 114 ≤ subtotal K (hot L) ∧
      census 1 1 K ≤ subtotal K (near L) + 5 := by
  let Z := subtotal K (emptyAt L)
  let P := subtotal K (occupied L)
  let V := census 1 1 K
  let N := subtotal K (count L)
  let B := subtotal K (lateHole L)
  let J := subtotal K (multiple L)
  let S := subtotal K (single L)
  let E := subtotal K (spare L)
  let G := N-2*P
  let q := 6*N + Z + B - 6*V
  have part : Z+P=V := by
    unfold Z P V subtotal
    rw [←census_add];apply congrArg (census 1 1)
    funext x;unfold occupied emptyAt;split <;>simp
  have wt : 2*P ≤ N := by
    unfold P N subtotal
    rw [←census_mul];apply census_mono
    intro x
    have t : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    rw [Nat.mul_left_comm 2]
    apply Nat.mul_le_mul_left
    unfold occupied;split <;>omega
  have lo : 10 ≤ E := local_min h w s
  have res : 60*V + 24*S + 12*J + E ≤ 60*N + 10*Z + 10*B := residual h w s
  have sp : 250*Z + 240*S ≤ 300*P + 7*E := RP.single_reserve h w s
  have vq : q + 6*V = 6*N+Z+B := by unfold q;omega
  have t : 24*S + 12*J + E ≤ 10*q := by omega
  have u : 240*S + 300*G + 50*B ≤ 50*q + 7*E := by unfold G;omega
  have f (ss : S=1) (e : E<20) (j : J=0) (b : B=0) : q≠4 := by
    have m : 50*Z+40 < 60*P := gap h w s j b e ss
    omega
  change 1302*V + 576*S = 1431*N + 480*B at eq
  have se : 2*Z + 576*S + 129*G = 260*q + 220*B := by
    clear f lo res sp u t
    unfold G;omega
  have limit := bounds lo (global_cap h w s) t u f se
  clear f res sp eq vq part wt
  have m : J=0 := by omega
  have zero : S=0 := by omega
  have g : G=0 := by omega
  have a : B=0 → 12 ≤ E := by
    intro b
    refine twelve h w s ?_
    change subtotal K (multiple L) = 0 at m
    change subtotal K (single L) = 0 at zero
    change subtotal K (lateHole L) = 0 at b
    unfold subtotal at m zero b
    unfold lateHole at b
    simp only [subtotal,Contact.rebate,Nat.mul_add,census_add];omega
  have y : 4*Z ≤ 8*subtotal K (hot L) + 5*E := crossing h w s
  have z : 4*V ≤ 4*subtotal K (near L) + E + 2*S := direct h w s m
  rw [g,zero] at se

  refine ⟨m,zero,?_⟩
  change E ≤ 20 ∧ _ ∧ V ≤ _
  by_cases r : B = 0
  · have := a r;clear a;omega
  clear a
  by_cases e : q=1
  · rw [e] at t se;omega
  omega

end Ternary.Active.Refine.Foot.Offset.HubTight
