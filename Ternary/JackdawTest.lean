import Ternary.JackdawPair

/-! A basin of size at most three protects its children. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

variable {i : Fin (d+1)} {R : Fin (d+1) → Prop}

/-- Inside the remaining part of a basin there is no third target. -/
theorem other (r : Basin L R) (c : Child L i A) (ri : R i)
    {j k : Fin d} (rj : R (old i j)) (rk : R (old i k)) (ne : j≠k) :
    Back A j k := by
  intro l p
  have rl := r.closed _ _ rj (joint_old c p)
  have u := r.small i (old i j) (old i k) (old i l) ri rj rk rl
    (Ne.symm (old_ne i j)) (Ne.symm (old_ne i k)) (fun e => ne (old_inj i _ _ e))
  rcases u with e|e|e
  · exact (old_ne _ _ e).elim
  · exact (joint_ne p (old_inj i _ _ e).symm).elim
  exact old_inj i _ _ e

theorem brief_child (r : Basin L R) (c : Child L i A) (ri : R i)
    {j : Fin d} (rj : R (old i j)) : Short A j := by
  constructor
  · intro k l a b
    have rk := r.closed _ _ rj (joint_old c a)
    exact (other r c ri rj rk (joint_ne a) l b).symm
  intro k a
  have rk := r.closed _ _ rj (joint_old c a)
  exact other r c ri rk rj (Ne.symm (joint_ne a))

theorem under_three (r : Basin L R) (ri : R i)
    {j k : Fin d} (rj : R (old i j)) (rk : R (old i k)) (ne : j≠k)
    (p : FlareCut.Balanced L) (h : Each L U i) :
    Outside (singles L i) (singles U i) j k := by
  rintro x ⟨l,a,b,e⟩
  apply Classical.byContradiction;intro bad
  have rl := r.closed _ _ ri ((loss p i x (h x) bad).2 l e)
  have t := r.small i (old i j) (old i k) (old i l) ri rj rk rl
    (Ne.symm (old_ne i j)) (Ne.symm (old_ne i k)) (fun t => ne (old_inj i _ _ t))
  rcases t with u|u|u
  · exact old_ne _ _ u
  · exact a (old_inj i _ _ u)
  exact b (old_inj i _ _ u)

end Ternary.Jackdaw
