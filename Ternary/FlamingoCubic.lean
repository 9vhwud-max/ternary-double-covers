import Ternary.FlamingoAngle

namespace Ternary.Flamingo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider

/-! Two-colour counting with the diagonal separated. -/

section
open Dotterel

def rays (L : List (Box d)) (J : List (Fin d)) (v : Window d) := total J (arm L v)
def rims (L : List (Box d)) (J : List (Fin d)) (v : Window d) := total J (rim L v)
noncomputable def fees (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (fun i => total J (bad L v i))
noncomputable def opensAt (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  total J (fun j => total J (door L v j))

noncomputable def tripleTotal (J : List (Fin d)) (g : Fin d → Fin d → Fin d → Nat) :=
  total J (fun k => total J (fun i => total J (g k i)))

theorem delta_list (hj : J.Nodup) (hi : i∈J) (a : Nat) :
    total J (fun j => if j=i then a else 0)=a := by
  have z : total (J.erase i) (fun j => if j=i then a else 0) =
      total (J.erase i) (fun _ => 0) := by
    apply equal_on
    intro j h
    exact ite_eq_right (fun g => hj.not_mem_erase (g ▸ h))
  rw [FiberPair.total_perm (List.perm_cons_erase hi),total_cons,ite_eq_left (Eq.refl i),z]
  simp [total_const]

noncomputable def bin (L : List (Box d)) (v : Window d) (k : Fin d) (a : Bool) (i : Fin d) :=
  if colour L v i k=a then arc L v i k else 0

theorem bins (L : List (Box d)) (v : Window d) (hj : J.Nodup) (hk : k∈J) :
    total J (bin L v k false)+total J (bin L v k true)+
    (total J (fun i => bad L v i k)+arm L v k) = rays L J v*arm L v k := by
  have e (i : Fin d) :
      bin L v k false i+bin L v k true i+(bad L v i k+(if i=k then arm L v k else 0))=
      arm L v i*arm L v k := by
    rw [←arc_sum, Nat.add_assoc (arc L v i k)]
    unfold bin; cases colour L v i k <;> simp
  have q := congrArg (total J) (funext e)
  simpa only [total_plus,delta_list hj hk,scale_back,rays] using q

theorem pairs_in_bins (L : List (Box d)) (v : Window d) (J : List (Fin d)) (k : Fin d) :
    total J (fun i => total J (angle L v k i)) =
    (total J (bin L v k false))^2+(total J (bin L v k true))^2 := by
  have he (i j : Fin d) : angle L v k i j =
      bin L v k false i*bin L v k false j+bin L v k true i*bin L v k true j := by
    unfold bin angle
    cases colour L v i k <;> cases colour L v j k <;> simp
  have eq (i : Fin d) : total J (angle L v k i)=
      bin L v k false i*total J (bin L v k false)+
      bin L v k true i*total J (bin L v k true) := by
    rw [show angle L v k i=_ from funext (he i),total_plus,total_scale,total_scale]
  simp only [eq,total_plus,scale_back,Nat.pow_two]

theorem bins_price (a b c D t : Nat) (ht : t≤1) (he : a+b+c=D*t) :
    t*D^2≤2*(a^2+b^2)+2*D*c := by
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
  · simp
  rw [Nat.mul_one] at he
  rw [←he]
  have := Brant.sq_amgm a b
  have := Nat.zero_le (c*c)
  grind

theorem point_price (L : List (Box d)) (v : Window d) (hj : J.Nodup) :
    rays L J v^3 ≤ 2*tripleTotal J (angle L v)+2*rays L J v*(fees L J v+rays L J v) := by
  have b (k : Fin d) (hk : k∈J) : arm L v k*rays L J v^2 ≤
      2*total J (fun i => total J (angle L v k i))+
      2*rays L J v*(total J (fun i => bad L v i k)+arm L v k) := by
    rw [pairs_in_bins]
    exact bins_price _ _ _ _ _ (arm_bound L v k) (bins L v hj hk)
  have hp := total_le _ _ _ b
  rw [scale_back,total_plus,total_scale,total_scale,total_plus,
    transpose J J (fun k i => bad L v i k)] at hp
  rw [Nat.pow_succ,Nat.mul_comm (rays L J v^2)]
  exact hp
end

/-! The cubic transfer inequality for arbitrary clean grids. -/

section
open Dotterel

theorem sum_diagonal (L : List (Box d)) (v : Window d) (hj : J.Nodup) :
    tripleTotal J (diagonal L v)=rays L J v^2 := by
  have e (k : Fin d) :
      total J (fun i => total J (diagonal L v k i))=rays L J v*arm L v k := by
    rw [rays,←scale_back]
    exact equal_on J (fun i hi => delta_list hj hi _)
  simp only [tripleTotal,e,total_scale,rays,Nat.pow_two]

theorem sum_invoice (L : List (Box d)) (v : Window d) (hj : J.Nodup) :
    tripleTotal J (invoice L v)=
      2*(rays L J v*fees L J v+2*(rims L J v*opensAt L J v))+rays L J v^2 := by
  have turn : total J (fun k => total J (fun i => total J (fun j => rim L v i*door L v j k))) =
      rims L J v*opensAt L J v := by
    simp only [total_scale,scale_back]
    rw [transpose J J (fun k j => door L v j k)]; rfl
  have back : total J (fun k => total J (fun i => total J (fun j => rim L v j*door L v i k))) =
      rims L J v*opensAt L J v := by
    simp only [total_scale,scale_back]
    rw [transpose J J (fun k i => door L v i k)]; rfl
  have a : tripleTotal J (invoice L v) =
      2*(total J (fun k => total J (fun i => total J (fun j => arm L v k*bad L v i j)))+
        total J (fun k => total J (fun i => total J (fun j => rim L v i*door L v j k)))+
        total J (fun k => total J (fun i => total J (fun j => rim L v j*door L v i k))))+
      tripleTotal J (diagonal L v) := by
    unfold tripleTotal invoice
    simp only [total_plus,total_scale]
  rw [a,turn,back,sum_diagonal L v hj]
  simp only [total_scale,scale_back,rays,fees]; omega

variable (P : Field L J)

theorem sum_angles :
    P.sum (fun v => tripleTotal J (angle L v)) ≤ P.sum (fun v => tripleTotal J (invoice L v)) := by
  unfold tripleTotal
  have h := total_le J _ _ (fun k hk =>
    total_le J _ _ (fun i hi => total_le J _ _ (fun j hj => angle_payment P hk hi hj)))
  simp only [P.swap]
  exact h

theorem cubic_algebra (a b r w : Nat) : 2*(2*(a*b+2*(r*w))+a^2)+2*a*(b+a)=
    8*(r*w)+6*(a*b)+4*a^2 := by grind

/-- The losses from intersecting full lines are paid by actual openings and
only those swollen pairs which occur together with a full third direction. -/
theorem cubic :
    P.sum (fun v => rays L J v^3) ≤
      8*P.sum (fun v => rims L J v*opensAt L J v)+
      6*P.sum (fun v => rays L J v*fees L J v)+4*P.sum (fun v => rays L J v^2) := by
  have a := P.le (fun v _ => point_price L v P.nodup)
  rw [P.add,P.mul] at a
  have b := sum_angles P
  have c : 2*P.sum (fun v => tripleTotal J (invoice L v))+
      P.sum (fun v => 2*rays L J v*(fees L J v+rays L J v)) =
      8*P.sum (fun v => rims L J v*opensAt L J v)+
      6*P.sum (fun v => rays L J v*fees L J v)+4*P.sum (fun v => rays L J v^2) := by
    rw [←P.mul,←P.add,←P.mul,←P.mul,←P.mul,←P.add,←P.add]
    apply P.eqSum
    intro v _
    rw [sum_invoice L v P.nodup,cubic_algebra]
  omega
end

end Ternary.Flamingo
