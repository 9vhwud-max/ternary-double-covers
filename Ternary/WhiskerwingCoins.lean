import Ternary.SpecklewingInterior

/-! Carrying source weights to one-step pins. -/
namespace Ternary.Whiskerwing
open Lower Chart
set_option maxHeartbeats 5760000
set_option maxRecDepth 5766

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}

/-- Collect weighted sources one move away. -/
noncomputable def purse (L : List (Box d)) (f : Weight d)
    (i k : Fin d) : Weight d :=
  alt k (fun x => f x * tick L x i)

/-- Both directions must be paid for at a pin. No pin earns more than d. -/
noncomputable def coin (L : List (Box d)) (f : Weight d)
    (i j k : Fin d) (z : Window d) : Nat :=
  if Signal L z i j k then min d (min (purse L f i k z) (purse L f j k z)) else 0

theorem caps (L : List (Box d)) (f : Weight d) (i j k : Fin d) (z : Window d) :
    coin L f i j k z ≤ d ∧ coin L f i j k z ≤ purse L f i k z ∧
    coin L f i j k z ≤ purse L f j k z := by
  unfold coin
  split <;> omega

theorem pin_of_payment (h : 0 < coin L f i j k z) :
    Signal L z i j k ∧ countAt L z=2 := by
  by_cases e : Signal L z i j k
  · exact ⟨e,(Exists.choose_spec e).hit⟩
  simp [coin,e] at h

theorem collect (hs : Signal L z i j k) (p : Hop k v z)
    (hi : tick L v i=1) (hj : tick L v j=1) (hf : f v ≤ d) :
    f v ≤ alt k (coin L f i j k) v := by
  have a : f v ≤ purse L f i k z := by
    simpa only [purse,hi,Nat.mul_one] using p.symm.pays (fun x => f x * tick L x i)
  have b : f v ≤ purse L f j k z := by
    simpa only [purse,hj,Nat.mul_one] using p.symm.pays (fun x => f x * tick L x j)
  apply Nat.le_trans _ (p.pays (coin L f i j k))
  rw [coin,ite_eq_left hs]
  omega

theorem claim (h : Double L) (u : Match L v i j k) (hp : Firm L [i,j,k] v)
    (hf : f v ≤ d) :
    f v ≤ alt k (coin L f i j k) v + alt k (coin L f j i k) v := by
  obtain ⟨z,p,e|e⟩ := forward h u hp
  · exact Nat.le_trans (collect e p u.hi u.hj hf) (Nat.le_add_right ..)
  exact Nat.le_trans (collect e p u.hj u.hi hf) (Nat.le_add_left ..)

end Ternary.Whiskerwing
