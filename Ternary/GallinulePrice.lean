import Ternary.GallinuleMoment

namespace Ternary.Gallinule
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo

/-! A mixed-moment estimate that uses the incompatibility of a rim and an opened line. -/

section
open Dotterel

theorem avoid (h : Cell L J v) (hk : k∈J) :
    rim L v k*total J (door L v k)=0 := by
  rw [←total_scale]
  have eq := equal_on J (g:=fun _ => 0) (fun _ hi => (door_cost h hi hk).2)
  rw [eq,total_const,Nat.zero_mul]

theorem mixed_product (a b c : Nat) (hc : c≤1) (h : c*a=0) :
    8*b*a+c*b^2 ≤ 16*a^2+b^2 := by
  by_cases h0 : c=0
  · have := Brant.sq_amgm (4*a) b
    grind
  have : c=1 := by omega
  rw [this,Nat.one_mul] at h
  simp [this,h]

theorem tilt (u R O U : Nat) (h : 8*R*O+R*R^2≤16*U+R^2*u) :
    128*(R*O)≤256*U+8*u*R^2+u^2*R := by
  have e := Nat.mul_le_mul_right R (Brant.sq_amgm u (4*R))
  grind

theorem interaction (h : Cell L J v) :
    128*(rims L J v*opensAt L J v) ≤ 256*spread2 L J v+
      8*J.length*rims L J v^2+J.length^2*rims L J v := by
  apply tilt
  have t := total_le J _ _ (fun k hk => mixed_product _ (rims L J v) _
    (rim_bound L v k) (avoid h hk))
  rw [total_plus,total_scale,scale_back,total_plus,total_scale,total_const] at t
  exact t

def over (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  if countAt L v=2 then useAt L J v-J.length else 0

theorem ray_cap (h : Cell L J v) :
    2*rays L J v≤J.length+over L J v := by
  by_cases e : countAt L v=2
  · have he (i : Fin d) (hi : i∈J) : arm L v i≤live L v i := by
      rw [h.parity hi,Flamingo.arm]
      split
      · next eq => rw [eq]; decide
      omega
    have q := total_le _ _ _ he
    rw [over,ite_eq_left e,useAt,rays]
    omega
  have z (i : Fin d) (hi : i∈J) : arm L v i=0 := by
    have := twice h.exactCover v
    have ne : loadAt L v i≠3 := fun eq => by have := q_point h hi eq; omega
    simp [Flamingo.arm,ne]
  simp [rays,equal_on J z,total_const]

theorem fee_cap (L : List (Box d)) (J : List (Fin d)) (v : Window d) :
    fees L J v≤J.length^2 := by
  have h (i j : Fin d) : bad L v i j≤1 := by
    unfold bad; split
    · decide
    exact on_bound _
  have b := total_le J _ _ fun i _ => total_le J _ _ fun j _ => h i j
  simpa only [fees,total_const,Nat.one_mul,Nat.pow_two] using b

theorem fee_product (h : Cell L J v) :
    2*(rays L J v*fees L J v)≤J.length*fees L J v+J.length^2*over L J v := by
  have t := Nat.mul_le_mul_right (fees L J v) (ray_cap h)
  have f := Nat.mul_le_mul_left (over L J v) (fee_cap L J v)
  rw [Nat.add_mul,Nat.mul_assoc] at t
  rw [Nat.mul_comm _ (J.length^2)] at f
  omega
end

/-! Eliminating both mixed moments with one common price. -/

section
theorem combine (u C B DG D R G T R2 U X W Z : Nat)
    (cubic_price : C≤8*B+6*DG+4*D)
    (mix_price : 128*B≤256*U+8*u*R2+u^2*R)
    (fee_price : 2*DG≤u*G+u^2*X)
    (joint_price : 4*R2+24*G≤D+4*23*u*W+u^2*T+4*R)
    (fork_price : 4*U≤u^3*T+3*u*Z+4*(u*R)) :
    16*C ≤ (2*u+64)*D+(u^2+264*u)*R+
      184*u^2*W+66*u^3*T+192*u*Z+48*u^2*X := by
  have e := Nat.mul_le_mul_left (2*u) joint_price
  grind

variable (P : Field L J)

/-- The cubic moment priced entirely by lower moments, heavy points,
their non-live directions, and light excess. -/
theorem price :
    16*P.sum (fun w => rays L J w^3) ≤
    (2*J.length+64)*P.sum (fun w => rays L J w^2)+
    (J.length^2+264*J.length)*P.sum (rims L J)+184*J.length^2*P.sum (account L J)+
    66*J.length^3*P.sum (storm L)+192*J.length*P.sum (offSquare L J)+
    48*J.length^2*P.sum (over L J) := by
  have b := P.le (fun _ hv => interaction hv)
  have e := P.le (fun _ hv => fee_product hv)
  simp only [P.mul,P.add] at b e
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ (cubic P) b e
    (joint P 23 (by decide)) (forks_relaxed P)
end

end Ternary.Gallinule
