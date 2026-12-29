import Ternary.LeaftosserNeed

/-! Every blocked free direction leads to a receiver of the very same class. -/
namespace Ternary.Leaftosser
open Lower Chart
set_option maxHeartbeats 5010000
set_option maxRecDepth 5016

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly

theorem awake (hf : send L r m D ≠ 0) :
    Hot L r m ∧ net L r m D = -2 ∧ Appears L r m D := by
  unfold send signAt at hf
  split at hf
  · next ht =>
    split at hf
    · next hu =>
      refine ⟨ht,hu,?_⟩
      exact Classical.byContradiction fun he => by have := absent he; omega
    omega
  omega

theorem real_negative (hf : send L r m D ≠ 0) :
    ∃ a ∈ L, bid r m a < 0 ∧ Free r a.1 = D ∧ 2 ≤ Root.agreement r a.1 := by
  obtain ⟨ht,hv,_⟩ := awake hf
  apply Classical.byContradiction
  intro hn
  have he : 0 ≤ net L r m D := by
    apply zsum_nonneg
    intro a ha
    by_cases h : Blossomhead.entry r m D a < 0
    · have e := entry_free (a:=a) (r:=r) (m:=m) (D:=D) (by omega)
      rw [Blossomhead.entry,ite_eq_left ⟨e.1,e.2.1⟩] at h
      have hj : Root.agreement r a.1 ≠ 1 := by
        intro t
        have hy := member_le ha (oneNeg r m)
        rw [oneNeg,ite_eq_left ⟨t,h⟩] at hy
        have hz := ht.2.2.2
        unfold tickets at hz
        omega
      exact False.elim (hn ⟨a,ha,h,e.2.1,by omega⟩)
    omega
  omega

theorem reply (hf : send L r m D ≠ 0) (hi : D i) (hc : ¬ Clear L r m i) :
    receive L r (other m i) D = 1 := by
  obtain ⟨ht,hv,hp⟩ := awake hf
  have he : Rival L r (other m i) D := by
    apply Classical.byContradiction
    intro h
    apply hc
    intro a ha hb
    rcases hb with hn|hn
    · have e := unique_fan ht.1 hp (negative_present ha hn)
      rw [e] at hi
      exact hi
    exact Classical.byContradiction fun he => h ⟨a,ha,hn,i,hi,he⟩
  rw [receive,ite_eq_left ⟨by rw [net_flip hi,hv]; rfl,he⟩]

end Ternary.Leaftosser
