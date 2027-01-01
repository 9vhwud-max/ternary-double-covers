import Ternary.FreesiaSupplyCompare

/-! The complete graph on a nonconstant list has at least one spanning cut. -/
namespace Ternary.FreesiaCut
open Cycle Lift
set_option maxHeartbeats 17400000
set_option maxRecDepth 17406

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
def Changes (x : List α) (f : α → β) := ∃ a ∈ x, ∃ b ∈ x, f a≠f b

theorem cut_size (x : List α) (f : α → β) (h : Changes x f) :
    x.length≤forward (fun a b => test (f a≠f b)) x + 1 := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have far : ∃ b ∈ x, f a≠f b := by
      apply Classical.byContradiction
      intro neg
      have e (b : α) (hb : b ∈ a::x) : f a=f b := by
        rcases List.mem_cons.mp hb with rfl|hb
        · rfl
        exact Classical.byContradiction fun hn => neg ⟨b,hb,hn⟩
      obtain ⟨s,hs,t,ht,ne⟩ := h
      exact ne ((e s hs).symm.trans (e t ht))
    obtain ⟨b,hb,ne⟩ := far
    rw [List.length_cons,forward]
    by_cases tail : Changes x f
    · have p := total_at (fun i => test (f a≠f i)) hb
      rw [yes ne] at p
      have := ih tail
      omega
    have e : total x (fun i => test (f a≠f i))=total x (fun _ => 1) :=
      equal_on x (fun i hi => yes (fun eq => ne (eq.trans
        (Classical.byContradiction fun g => tail ⟨i,hi,b,hb,g⟩))))
    rw [e,total_const,Nat.one_mul]
    omega

end Ternary.FreesiaCut
