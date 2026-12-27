import Ternary.HawfinchTier

/-! Sections of size at most two in a balanced list. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem side_ext {s t : Side} (h : ∀ a, s.hit a=1 ↔ t.hit a=1) : s=t := by
  revert h
  cases s <;> cases t <;> rename_i a b <;> revert a b <;> decide +kernel

theorem box_ext {b c : Box d} (h : ∀ x, hit b x=hit c x) : b=c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have eq : b.1=c.1 := by
      apply side_ext
      intro a
      constructor
      · intro e
        obtain ⟨x,hx,_⟩ := Goldcrest.meet_self b.2
        have hp : hit c (a,x)=1 := (h (a,x)).symm.trans (by simp [hit,e,hx])
        exact (Goldcrest.hit_split hp).1
      intro e
      obtain ⟨x,hx,_⟩ := Goldcrest.meet_self c.2
      have hp : hit b (a,x)=1 := (h (a,x)).trans (by simp [hit,e,hx])
      exact (Goldcrest.hit_split hp).1
    obtain ⟨z,hz,_⟩ := Goldcrest.meet_self c
    have u := (Goldcrest.hit_split hz).1
    refine Prod.ext eq (ih ?_)
    intro x
    simpa [hit,eq,u] using h (z.1,x)

theorem twin {b c : Box d} (p : FlareCut.Balanced A) (s : A.length≤2)
    (hb : b∈A) (hc : c∈A) : b=c := by
  cases A with
  | nil => cases hb
  | cons t A =>
    cases A with
    | nil => exact (List.mem_singleton.mp hb).trans (List.mem_singleton.mp hc).symm
    | cons u A =>
      have hn : A=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at s;omega)
      subst A
      have ht : t=u := by
        apply box_ext
        intro x
        have he := p x
        rw [Goldcrest.tally_head,Goldcrest.tally_head,show tally [] x=0 from rfl] at he
        have := Goldcrest.hit01 t x
        have := Goldcrest.hit01 u x
        omega
      subst u
      simp at hb hc
      exact hb.trans hc.symm

end Ternary.Icterine
