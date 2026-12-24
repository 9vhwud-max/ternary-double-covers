import Ternary.HarrierSaturation

/-! How equality forces support geometry in every dimension. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis

structure Core (L : List (Box d)) : Prop where
  double : Double L
  a : C L 0=2
  b : C L 1=0
  mate : ∀ i, ∃ j, i≠j ∧ Xij L i j=4 ∧ ∀ l, l≠j → Xij L i l=0
  rigid : ∀ {i j k}, Distinct i j k → 0<count L i j k →
    Loose L i j k ∧ count L i j k=5 ∧
    (∀ v, 2 ≤ packet L i j k v ∧ packet L i j k v ≤ 4) ∧
    ((∀ u, 3 ≤ packet L k j i u) → ∃ v, packet L i j k v=2)

theorem core (hd : 3≤d) (h : Double L) (a : C L 0=2) (b : C L 1=0)
    (c : C L 2=2*d) (t : 6*C L 3 ≤ 5*d*(d-2)) : Core L := by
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
  obtain ⟨g,G⟩ := (matching_bound H z j0 r).2 (by rw [k,Nat.add_sub_cancel])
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
  refine ⟨h,a,b,mates hx p G,?_⟩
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
  refine ⟨⟨D.1,D.2.1,D.2.2,a1,b1,c1⟩,e5,?_,?_⟩
  · intro v; rw [← packet_up hx p D]; exact packet_range U T v
  · intro w
    have D' : Distinct k j i := ⟨D.2.2.symm,D.2.1.symm,D.1.symm⟩
    obtain ⟨v,r⟩ := thin U T (fun u => by rw [packet_up hx p D']; exact w u)
    rw [packet_up hx p D] at r
    exact ⟨v,r⟩

end Ternary.Harrier
