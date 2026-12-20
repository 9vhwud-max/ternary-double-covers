import Ternary.Partner
import Ternary.ExtraSize
import Ternary.MixedFiber

/-! The stronger necessary bounds do not restore sufficiency. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart
variable {d : Nat} {L : List (Box d)}

def rangeScreen (B : List (Box 5)) (E : Window 5 → Bool) : Bool :=
  screen B E && decide (9 ≤ B.length) && decide (197 ≤ census 1 1 (mask E))

theorem range_iff (B : List (Box 5)) (E : Window 5 → Bool) :
    rangeScreen B E = true ↔ Trial B (mask E) ∧ 98 ≤ subtotal (mask E) (occupied B) := by
  rw [rangeScreen,Bool.and_eq_true,Bool.and_eq_true,screen_iff,decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨t,_⟩,_⟩,lo⟩
    have := t.totals.1
    have := t.unit
    exact ⟨t,by omega⟩
  rintro ⟨t,lo⟩
  have := t.totals.1
  have := t.unit
  exact ⟨⟨⟨t,by omega⟩,nine t (by omega)⟩,by omega⟩

theorem reduced_range (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ B E, B.Nodup ∧ (∀ b ∈ B, b ∈ types) ∧ 9 ≤ B.length ∧ B.length ≤ 135 ∧
      197 ≤ census 1 1 (mask E) ∧ census 1 1 (mask E) ≤ 1023 ∧ rangeScreen B E = true := by
  obtain ⟨K,a,i,S,sz,_,m,_⟩ := focus_five h w small
  obtain ⟨U,F,sub,r,p,g⟩ := prune h S.binary S.closed m
  obtain ⟨B,J,t,e,_⟩ := reduce h w S sz sub r p g
  have lo : 197 ≤ census 1 1 J := by rw [e]; exact (Extra.core_size h r p).2.2
  have a := t.unit
  have b := t.totals.1
  let E (x) := decide (J x = 1)
  have eq : mask E = J := by
    funext x
    by_cases k : J x = 1
    · simp [mask,E,k]
    simp [mask,E,show J x = 0 by have := t.binary x; omega]
  refine ⟨B,E,distinct t,fun b _ => alphabet.2.2.2 b,nine t (by omega),t.total,?_,?_,?_⟩
  · rw [eq]; exact lo
  · rw [eq]; exact t.totals.2.2.2
  rw [range_iff,eq]
  exact ⟨t,by omega⟩

theorem Mixed.still_accepted : rangeScreen Mixed.B Mixed.E = true := by
  rw [rangeScreen,Mixed.accepted,Mixed.length,Mixed.totals.2.2]
  decide

theorem screen_not_empty :
    ¬ (∀ B E, B.Nodup → 8 ≤ B.length → B.length ≤ 135 → screen B E = false) := by
  intro clear
  have p := clear Mixed.B Mixed.E (distinct Mixed.trial)
    (by rw [Mixed.length]; decide) (by rw [Mixed.length]; decide)
  rw [Mixed.accepted] at p
  contradiction

end Ternary.Active.Refine.Foot
