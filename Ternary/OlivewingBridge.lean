import Ternary.MoorhenOrient

/-! A common occurrence at two letters of a live line. -/
namespace Ternary.Olivewing
open Lower Chart
set_option maxHeartbeats 5880000
set_option maxRecDepth 5886

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen

theorem at_mark (hb : b∈units L v) : mark b v=1 := by
  have h := of_decide_eq_true (List.mem_filter.mp hb).2
  exact ite_eq_left h

theorem skip_to_third (f : Firm L [i,k] v) (hb : b∈units L v)
    (nc : b∉units L (child v k t)) (ne : a≠t) : b∈units L (child v k a) := by
  have h := clean_pair (f.1 k (by simp)) (by simp) (same _ _) hb
  have g : omission (axis b k)=t := by
    apply Classical.byContradiction
    intro n
    exact nc (carry_letter hb h n)
  exact carry_letter hb h (by rw [g]; exact ne.symm)

theorem bridge (h : Double L) (f : Firm L [i,k] v)
    (ak : tick L v k=1) (p : Hop k v z) :
    ∃ b, b∈units L v ∧ b∈units L z := by
  obtain ⟨u,w,hu,uw,rfl⟩ := p
  obtain ⟨m,mu,mw⟩ := last_ink uw
  have st (a : Ink) : shares [i,k] v (child v k a) :=
    (same _ _).update (i:=k) (by simp) _
  apply Classical.byContradiction
  intro no
  have cost (b : Box d) (hb : b∈L) :
      mark b v + mark b (child v k w) ≤ mark b (child v k m) := by
    by_cases hv : vol v b=1
    · have hp := recorded hb hv
      have bad : b∉units L (child v k w) := fun q => no ⟨b,hp,q⟩
      have neg : vol (child v k w) b≠1 := fun q => bad (recorded hb q)
      have keep := skip_to_third f hp bad mw
      rw [at_mark keep]
      simp [mark,hv,neg]
    by_cases hz : vol (child v k w) b=1
    · have hp := recorded hb hz
      have bad : b∉units L (child (child v k w) k u) := by
        have e : child (child v k w) k u=v := by
          rw [child,child,put_twice,←hu,put_back]
        rw [e]; exact fun q => no ⟨b,q,hp⟩
      have keep := skip_to_third (change_base f (st w)) hp bad mu
      have eq : child (child v k w) k m=child v k m := put_twice _ _ _ _
      rw [eq] at keep
      rw [at_mark keep]
      simp [mark,hv,hz]
    simp [mark,hv,hz]
  have hh := total_le L _ _ cost
  rw [total_plus,count_marks,count_marks,count_marks] at hh
  have := nonempty h ak
  have := whole h (tick_live ak) w
  have := f.2 _ (st m)
  omega

end Ternary.Olivewing
