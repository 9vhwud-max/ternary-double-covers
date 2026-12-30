import Ternary.WhiskerwingPurse

/-! Sum both orientations at a cost of two moves each. -/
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

theorem intact (h : Double L) (u : Match L v i j k)
    (e : rain L i j k v + bill L [j,k] i v + bill L [i,k] j v + bill L [i,j] k v=0) :
    Firm L [i,j,k] v := by
  refine ⟨?_,light_of_dry h (by omega)⟩
  intro r hr
  apply Classical.byContradiction
  intro bad
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · have := close_bill u.hi (same [r,j,k] v) (List.Subset.refl _) bad; omega
  · have := close_bill u.hj (same [r,i,k] v) (by intro t ht; simp at ht ⊢; grind) bad; omega
  have := close_bill u.hk (same [r,i,j] v) (by intro t ht; simp at ht ⊢; grind) bad; omega

theorem dispatch (h : Double L) (g : ∀ x, f x ≤ d) (i j k : Fin d) (v : Window d) :
    f v * good L i j k v ≤ d*(rain L i j k v +
      bill L [j,k] i v + bill L [i,k] j v + bill L [i,j] k v) +
      alt k (coin L f i j k) v + alt k (coin L f j i k) v := by
  unfold Brant.good
  by_cases u : Match L v i j k
  · rw [yes u,Nat.mul_one]
    by_cases e : rain L i j k v +
        bill L [j,k] i v + bill L [i,k] j v + bill L [i,j] k v=0
    · have h' := claim h u (intact h u e) (g v)
      omega
    have hg := Nat.mul_le_mul_left d (Nat.one_le_iff_ne_zero.mpr e)
    rw [Nat.mul_one] at hg
    have := g v; omega
  rw [no u,Nat.mul_zero]
  exact Nat.zero_le _

noncomputable def demand (L : List (Box d)) (f : Weight d) : Triple d :=
  fun i j k => Brant.tally (fun v => f v * good L i j k v)

noncomputable def payment (L : List (Box d)) (f : Weight d) : Triple d :=
  fun i j k => Brant.tally (coin L f i j k)

theorem transport (h : Double L) (g : ∀ x, f x ≤ d) (i j k : Fin d) :
    demand L f i j k ≤ d*(64*haze L + fee L j k i + fee L i k j + fee L i j k) +
      2*payment L f i j k + 2*payment L f j i k := by
  have ht := census_mono 1 1 (dispatch h g i j k)
  simp only [census_add,census_mul] at ht
  apply Nat.le_trans ht
  apply Nat.add_le_add _ (alt_cost _ _)
  apply Nat.add_le_add _ (alt_cost _ _)
  rw [show census 1 1 (rain L i j k) = 64*haze L from rain_count L i j k]
  exact Nat.le_refl _

end Ternary.Whiskerwing
