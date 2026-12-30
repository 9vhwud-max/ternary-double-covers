import Ternary.SpecklewingFace

/-! Pins on a shared centre cannot coexist under the four transverse tests. -/
namespace Ternary.Specklewing
open Lower Chart
set_option maxHeartbeats 5750000
set_option maxRecDepth 5756

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap

theorem incompat (p : Signal L z i j k) (q : Signal L z i j l) (kl : k≠l)
    (cap : ∀ w, shares [i,j,k,l] z w → countAt L w ≤ 2)
    (u : Clean L [j,k,l] z l) (w : Clean L [i,k,l] z l)
    (s : Clean L [j,l,k] z k) (t : Clean L [i,l,k] z k) : False := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  have eq := agree p q
  subst b
  obtain ⟨r,hr⟩ := letter (tick_live p.ask)
  obtain ⟨m,hm⟩ := letter (tick_live q.ask)
  apply exposed_faces (c:=child z i a) (L:=L) p.jk q.jk kl r m
  · intro x y d
    apply cap
    exact ((same [i,j,k,l] z).update (i:=i) (by simp) (some a)).trans
      ((inside (child z i a) j k l x y d).restrict (by intro t ht; simp at ht ⊢; grind))
  · intro x y
    rw [centre_flip kl,centre_four q.ij q.ik p.ik z hr]
    have h := uncovered (J:=[j,k,l]) q s t (by intro t ht; simp at ht ⊢; grind) x y
    simpa only [hm,Option.some.injEq,eq_comm] using h
  intro x y
  rw [centre_four p.ij p.ik q.ik z hm]
  have h := uncovered p u w (List.Subset.refl _) x y
  simpa only [hr,Option.some.injEq,eq_comm] using h

end Ternary.Specklewing
