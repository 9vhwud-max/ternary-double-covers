import Ternary.RedcrestFaces

/-! Collision under three pairwise source tests per fan. -/
namespace Ternary.Redcrest
open Lower Chart
set_option maxHeartbeats 5900000
set_option maxRecDepth 5906

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen
open Olivewing
open Bluehood

theorem opposed (h : Double L) (p : Fans L z i j k) (q : Fans L z i j l) (kl : k≠l)
    (cap : ∀ w, shares [i,j,k,l] z w → countAt L w ≤ 2)
    (u : Clean L [j,k,l] z l) (w : Clean L [i,k,l] z l)
    (s : Clean L [j,l,k] z k) (t : Clean L [i,l,k] z k) : False := by
  obtain ⟨v,a,p⟩ := p
  obtain ⟨v',b,q⟩ := q
  have eq := fans_agree h p q
  subst b
  obtain ⟨r,hr⟩ := letter (tick_live p.left.end_tick)
  obtain ⟨m,hm⟩ := letter (tick_live q.left.end_tick)
  apply exposed_faces (c:=child z i a) (L:=screen L z j k l)
    p.right.ik q.right.ik kl r m
  · intro x y d
    apply Nat.le_trans (screen_cap ..)
    apply cap
    exact ((same [i,j,k,l] z).update (i:=i) (by simp) (some a)).trans
      ((inside (child z i a) j k l x y d).restrict (by intro t ht; simp at ht ⊢; grind))
  · intro x y
    rw [centre_flip kl,centre_four q.ij q.left.ik p.left.ik z hr,screen_symm]
    have e := screen_face h q p.left.ik p.right.ik kl.symm t s x y hm
      (fun v hv => cap v (hv.restrict (by intro n hn; simp at hn ⊢; grind)))
    exact ⟨e.1,fun b hb n hn => e.2 b hb n (by simp at hn ⊢; grind)⟩
  intro x y
  rw [centre_four p.ij p.left.ik q.left.ik z hm]
  exact screen_face h p q.left.ik q.right.ik kl w u x y hr cap

theorem collision_cost (h : Double L) (p : Fans L z i j k) (q : Fans L z i j l) (kl : k≠l) :
    1 ≤ shower L i j k l z + dirty L i k l z + dirty L j k l z := by
  apply Nat.le_of_not_gt
  intro lt
  unfold dirty at lt
  have cap (v : Window d) (hv : shares [i,j,k,l] z v) : countAt L v≤2 := by
    have hu : storm L v ≤ shower L i j k l z := resample hv _
    have hr : countAt L v%2=0 := even_units h v
    unfold storm at hu
    split at hu <;> omega
  apply opposed h p q kl cap
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[j,k]) (Exists.choose_spec (Exists.choose_spec q)).left.end_tick (same [l,j,k] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[i,k]) (Exists.choose_spec (Exists.choose_spec q)).left.end_tick (same [l,i,k] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  · apply Classical.byContradiction; intro ne
    have := close_bill (I:=[j,l]) (Exists.choose_spec (Exists.choose_spec p)).left.end_tick (same [k,j,l] z)
      (by intro t ht; simp at ht ⊢; grind) ne
    omega
  apply Classical.byContradiction; intro ne
  have := close_bill (I:=[i,l]) (Exists.choose_spec (Exists.choose_spec p)).left.end_tick (same [k,i,l] z)
    (by intro t ht; simp at ht ⊢; grind) ne
  omega

end Ternary.Redcrest
