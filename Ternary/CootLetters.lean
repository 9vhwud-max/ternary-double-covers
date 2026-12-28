import Ternary.CootBill

/-! How many letter branches can retain all three sheets? -/
namespace Ternary.Coot
open Lower Chart
set_option maxHeartbeats 2650000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}

theorem misses {e : Sheet (d+1)} {u : Cut} (he : e∈Q) (hh : admits u e.1≠1) :
    (cutSheets u Q).length<Q.length := by
  induction Q with
  | nil => cases he
  | cons f Q ih =>
    rw [cutSheets,List.length_cons]
    rcases List.mem_cons.mp he with rfl|he
    · simp only [hh,ite_false]
      exact Nat.lt_succ_of_le (cut_bound Q u)
    have := ih he
    split <;> (try rw [List.length_cons]) <;> omega

theorem fixed_count {e : Sheet (d+1)} (he : e∈Q) (hh : e.1≠none) :
    total Q extra<Q.length := by
  induction Q with
  | nil => cases he
  | cons f Q ih =>
    rw [total_cons,List.length_cons]
    rcases List.mem_cons.mp he with rfl|he
    · have := (slot_count Q).2
      have hf : extra e=0 := by simp [extra,hh]
      omega
    have := ih he
    have ht : extra f≤1 := by unfold extra; split <;> decide
    omega

/-- At most one letter can retain the one-unit allowance. -/
theorem letters (Q : List (Sheet (d+1))) (hr : Ready Q) (h : Q.length≤3) :
    total Q extra≤1+(Q.length-2) ∧
    ((cutSheets (some 0) Q).length-2)+((cutSheets (some 1) Q).length-2)+
    ((cutSheets (some 2) Q).length-2) ≤ Q.length-2 := by
  have ha := cut_bound Q (some 0)
  have hb := cut_bound Q (some 1)
  have hc := cut_bound Q (some 2)
  rcases hr with ht|⟨e,he,a,hh⟩
  · have := (slot_count Q).2
    omega
  have hs := fixed_count he (by simp [hh])
  have hd (b : Fin 3) (hn : b≠a) : (cutSheets (some b) Q).length<Q.length := by
    apply misses he
    rw [hh]
    have hi : ∀ x y : Fin 3, x≠y → admits (some x) (some (.one y))≠1 := by decide
    exact hi b a hn
  have h0 : a=0 ∨ a=1 ∨ a=2 := by exact (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) a
  rcases h0 with rfl|rfl|rfl
  · have := hd 1 (by decide)
    have := hd 2 (by decide)
    omega
  · have := hd 0 (by decide)
    have := hd 2 (by decide)
    omega
  have := hd 0 (by decide)
  have := hd 1 (by decide)
  omega

end Ternary.Coot
