import Ternary.BeaconTightAxes
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


def good (L : List (Box d)) (K : Window d → Nat) (k l : Fin d) :=
  ∀ x, K x≠0 → serves L k x → Contact.hits L k l x=2

namespace Core
variable (f : Core L K a i j)
include f

theorem co (b : Bare L K a i j x) (ek : dims L i j k=1) (el : dims L i j l=1)
    (kl : k≠l) (gl : good L K k l) {u v : Cut}
    (u0 : u≠none) (un : u≠axis x k)
    {t} (n : K (put (put (put x k u) l v) j t) ≠ 0)
    (g : serves L k (put (put (put x k u) l v) j t)) :
    serves L l (put (put (put x k u) l v) j t) := by
  let y := put (put (put x k u) l v) j t
  have off : ¬serves L l (put y k none) := by
    have z : count L (put y k none)=0 := by
      apply Classical.byContradiction;intro p
      exact f.ordinary (f.closed n g none) (keep g none) p (axis_put_self _ _ _)
    intro h
    exact kl (High.only f.s f.m (f.closed n g none) z (keep g none) h)
  have no : ¬serves L l (put y k (axis x k)) := by
    intro p
    have z := f.positive (f.closed (f.closed n g (axis x k)) p (axis x l)) (keep p _)
      (by rw [axis_put_self];exact ord b el)
    change occ L K (put (put y k (axis x k)) l (axis x l))=1 at z
    unfold y at z
    rw [put_comm _ _ _ _ _ (Ne.symm (other ek).1),put_comm _ _ _ _ _ (Ne.symm kl),put_twice,put_back,
        put_comm _ _ _ _ _ (Ne.symm (other el).1),put_twice,put_back] at z
    have w := b.e
    simp only [allAt,sum4,sum3] at w
    cases t with
    | none => omega
    | some t => rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl <;>omega
  have b' := force (fun z => vote L (put y k z) l)
    (fun _ => by unfold vote;split <;>decide) (gl y n g) (ord b ek) u0 un
    (ite_eq_right off) (ite_eq_right no)
  have r : axis y k = u := by
    unfold y
    rw [axis_put_other _ _ _ _ (Ne.symm (other ek).1),axis_put_other _ _ _ _ (Ne.symm kl),axis_put_self]
  change vote L (put y k u) l ≠ 0 at b'
  rw [←r,put_back] at b'
  exact Classical.byContradiction (fun h => b' (ite_eq_right h))

theorem all (n : K x≠0) (g : serves L j x) {m : Fin d}
    (ek : dims L i j k=1) (em : dims L i j m=1) (z : count L x=0) :
    ∃ t, serves L k (put x j t) ∧ serves L m (put x j t) := by
  have a := f.there k (other ek).1 (other ek).2 x n g
  have c := f.there m (other em).1 (other em).2 x n g
  have e := f.star n z g
  have u (l) (b : l≠j) : vote L (put x j none) l = 0 := by
    rw [←e,put_back]
    exact ite_eq_right fun p => b (High.only f.s f.m n z p g)
  apply Classical.byContradiction;intro no
  have v (t) : vote L (put x j t) k + vote L (put x j t) m ≤ 1 := by
    have q : ¬(serves L k (put x j t) ∧ serves L m (put x j t)) := fun p => no ⟨t,p⟩
    unfold vote;split <;>split <;>grind
  simp only [Contact.hits,allAt,sum4,sum3,u k (other ek).1,u m (other em).1] at a c
  have := v (some 0);have := v (some 1);have := v (some 2);omega

end Core

end Ternary.Active.Refine.Foot.Offset.BeaconT
