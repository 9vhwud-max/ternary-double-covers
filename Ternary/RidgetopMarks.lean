import Ternary.RidgetopThrice

/-! A summable cost for one missing pair test. -/
namespace Ternary.Ridgetop
open Lower Chart
set_option maxHeartbeats 5910000
set_option maxRecDepth 5916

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
open Redcrest
variable {m : Fin d} {q : Nat}

noncomputable def blemish (L : List (Box d)) (i j : Fin d) (v : Window d) :=
  (if j=i then 1 else 0)*countAt L v + bill L [j] i v +
    bill L [i] j v + sweep [i,j] (storm L) v

noncomputable def rowLoss (L : List (Box d)) (i : Fin d) (v : Window d) :=
  sumI (fun j => blemish L i j v)

theorem sound_pair (h : Double L) (ai : tick L v i=1) (aj : tick L v j=1)
    (e : blemish L i j v=0) : i≠j ∧ Firm L [i,j] v := by
  unfold blemish at e
  refine ⟨?_,?_,?_⟩
  · intro g
    rw [ite_eq_left g.symm,Nat.one_mul] at e
    have := nonempty h ai; omega
  · intro r hr
    apply Classical.byContradiction
    intro bad
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · have := close_bill ai (same [r,j] v) (List.Subset.refl _) bad; omega
    have := close_bill aj (same [r,i] v) (by intro t ht; simp at ht ⊢; grind) bad; omega
  intro w hw
  have hu : storm L w ≤ sweep [i,j] (storm L) v := resample hw _
  have hr : countAt L w%2=0 := even_units h w
  have hz : storm L w=0 := by omega
  unfold storm at hz
  split at hz <;> omega

theorem marked_choice (h : Double L) (p : Ray L v z i k) (s : Ray L v z j k)
    (e : blemish L i j v=0) : Fans L z i j k ∨ Fans L z j i k := by
  obtain ⟨ne,f⟩ := sound_pair h p.ai s.ai e
  exact choose_fan h ne f p s

end Ternary.Ridgetop
