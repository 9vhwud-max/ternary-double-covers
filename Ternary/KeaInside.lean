import Ternary.KeaFive

/-! For a target with three inputs every intersecting singleton class contains it. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Inside (A : List (Box d)) (j k : Fin d) :=
  ∀ b∈A, (∃ t, axis b j=.one t) → ∃ u, axis b k=.one u

theorem extension (e : Inside A j k) {a : Fin d} (g : Joint A a j) : Joint A a k := by
  intro v
  obtain ⟨b,hb,f,z⟩ := g v
  exact ⟨b,hb,f,e _ hb z⟩

theorem three_pair {a b c : Fin d} (p : FlareCut.Balanced A) (s : A.length≤5)
    (x : Tri A a) (y : Tri A b) (z : Tri A c) (u : a≠b) (v : a≠c) (w : b≠c)
    (j : Fin d) (h : Solo A j) : ∀ t∈A, ∃ m, axis t j=.one m := by
  obtain ⟨r,hr,q,e⟩ := h
  have off {k} (g : Paired A k) : j≠k := by
    intro f;subst k
    obtain ⟨i,hi⟩ := g _ hr
    rw [e] at hi;contradiction
  obtain ⟨g,f⟩ := rigid_five p s x y z u v w
  have l := (rigid_five p s y x z u.symm w v).1
  have m := (rigid_five p s z x y v.symm w.symm u).1
  exact fun t ht => ⟨q,(f _ (off g) (off l) (off m) _ ht _ hr).trans e⟩

theorem three_in {x y z : Fin d} (p : FlareCut.Balanced A) (s : singlesAt A j≤5)
    (a : Joint A x j) (b : Joint A y j) (c : Joint A z j)
    (u : x≠y) (v : x≠z) (w : y≠z) (e : j≠k)
    {t : Box d} (ht : t∈A) (tj : ∃ r, axis t j=.one r) (tk : ∃ r, axis t k=.one r) :
    Inside A j k := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨x',rfl⟩ := old_onto j x (joint_ne a)
    obtain ⟨y',rfl⟩ := old_onto j y (joint_ne b)
    obtain ⟨z',rfl⟩ := old_onto j z (joint_ne c)
    obtain ⟨k',rfl⟩ := old_onto j k e.symm
    obtain ⟨r,h⟩ := tj
    have g : Solo (singles A j) k' := ⟨_,free_mem ht h,by rw [old_box];exact tk⟩
    have l : (singles A j).length≤5 := by rw [LimeProfile.singles];exact s
    have f := three_pair (LimeFree.evenSingles p j) l (reverse_tri a) (reverse_tri b)
      (reverse_tri c) (fun h => u (by rw [h])) (fun h => v (by rw [h]))
      (fun h => w (by rw [h])) k' g
    rintro t ht ⟨m,hm⟩
    rw [←old_box];exact f _ (free_mem ht hm)

end Ternary.Kea
