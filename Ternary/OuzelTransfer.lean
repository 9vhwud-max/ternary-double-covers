import Ternary.OuzelOutside

/-! Descent of all three active projections from the suspension. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

open Hazel Ibis Harrier

variable {x : Box d} {R : List (Box d)}

theorem odd_down (hx : pairs x=0) (p : Parts L x R) (D : Distinct i j k)
    (T : Sora.Active (rise x R) i.succ j.succ k.succ) : Sora.Active L i j k := by
  obtain ⟨v,w,h⟩ := T
  refine ⟨v,w,?_⟩
  have e : face (rise x R) (cube i.succ j.succ k.succ) i.succ k.succ v w=
      face L (cube i j k) i k v w := by
    unfold face
    rw [p,rise,total_cons,total_cons,total_cons,doublet_sum]
    have z (u : Z) : cube i.succ j.succ k.succ (atop (.omitOne u) x) = 0 := by
      simp [cube,atop_pair,hx]
    rw [z,z,z,show cube i j k x = 0 by simp [cube,hx]]
    simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_zero]
    apply same; intro y _
    rw [cube_up D y,Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
    rfl
  rw [←e]; exact h

theorem empty_five (hd : 3≤d) (h : Double L) (a : C L 0=2) (b : C L 1=0)
    (c : C L 2=2*d) (t : 6*C L 3 ≤ 5*d*(d-2)) :
    ∀ {i j k}, Distinct i j k → 0<count L i j k → Five L i j k := by
  obtain ⟨x,R,hx,p,r3,H,z,e,s,_,ranks⟩ := with_parts h a b
  obtain ⟨j,j0,r⟩ := star H z e
  have jn : j=0 := by
    by_cases q : j=0
    · exact q
    have := r 0 (Ne.symm q); omega
  subst j
  obtain ⟨o,U⟩ := getHub H z e j0 r
  obtain ⟨f,F⟩ := Wagtail.routing U
  have k : C (rise x R) 2 = 2*d := by rw [ranks 1 (by decide),b,Nat.add_zero,c]
  have q := Wagtail.exceptional (by omega) U F
  rw [k,Nat.add_sub_cancel,ranks 2 (by decide),c,show 2+1=3 by rfl] at q
  have eq : 5*(12*d*(2*(d+1)+1)) =
      5*(6*(d+1+2)*(2*d)+12*(2*d))+12*(5*d*(d-2)) := by
    have u : d-2+2=d := by omega
    grind
  have sat : 6*C R 3 ≤ 5*sumT (extra (rise x R)) := by
    rw [r3]
    clear r3
    omega
  intro i j k D n
  have ds : Distinct i.succ j.succ k.succ := by
    simp only [Distinct,ne_eq,Fin.succ_inj]; exact D
  have T := old_saturated R hx sat ds ((counts_old hx p i j k).symm ▸ n)
  have a1 := T.1.a; have b1 := T.1.b; have c1 := T.1.c
  rw [pair_up hx p D.1] at a1
  rw [pair_up hx p D.2.1] at b1
  rw [pair_up hx p D.2.2] at c1
  have e5 := T.2.1
  rw [old_cubes hx T.1,counts_old hx p] at e5
  exact ⟨⟨D.1,D.2.1,D.2.2,a1,b1,c1⟩,e5,odd_down hx p D T.2.2.1,
    odd_down hx p ⟨D.1.symm,D.2.2,D.2.1⟩ T.2.2.2.1,
    odd_down hx p ⟨D.2.1,D.1,D.2.2.symm⟩ T.2.2.2.2⟩

end Ternary.Ouzel
