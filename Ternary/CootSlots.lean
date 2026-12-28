import Ternary.CootOrder

/-! Keeping only the template slots that can survive a given cut. -/
namespace Ternary.Coot
open Lower Chart
set_option maxHeartbeats 2650000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}

def spare : List (Sheet (d+1)) → List (Sheet d)
  | [] => []
  | e::U => if e.1=none then e.2::spare U else spare U

theorem spare_slot {e : Sheet (d+1)} (he : e∈S) (hp : e.1=none) :
    e.2∈spare S := by
  induction S with
  | nil => cases he
  | cons f U ih =>
    rw [spare]
    rcases List.mem_cons.mp he with rfl|h
    · simp [hp]
    split
    · exact List.mem_cons_of_mem _ (ih h)
    exact ih h

theorem cut_bound (S : List (Sheet (d+1))) (u : Cut) :
    (cutSheets u S).length ≤ S.length := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons e S ih =>
    rw [cutSheets,List.length_cons]
    split <;> (try rw [List.length_cons]) <;> omega

theorem slot_count (S : List (Sheet (d+1))) :
    (spare S).length=total S extra ∧
    (cutSheets none S).length+total S extra≤S.length := by
  induction S with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons e S ih =>
    rcases ih with ⟨ih,h⟩
    by_cases he : e.1=none
    · simp [spare,cutSheets,extra,he,admits,ih,total_cons] <;> omega
    simp only [spare,he,ite_false,total_cons,List.length_cons,ih]
    have he' : extra e=0 := by simp [extra,he]
    rw [he',cutSheets]; split <;> (try rw [List.length_cons]) <;> omega

theorem marked_head {e : Sheet (d+1)} {b : Box (d+1)} {u : Cut}
    (hm : Matches e b) (h : shows u b.1=1) : admits u e.1=1 := by
  have he := hm.1
  cases hx : e.1 with
  | some s => simp [hx] at he; rw [admits,←he]; exact h
  | none =>
    simp [hx] at he
    cases u with
    | some v => rfl
    | none =>
      have hh : ∀ s, isPair s=1 → shows none s≠1 := by
        intro s; cases s <;> rename_i a <;> revert a <;> decide
      exact False.elim (hh _ he h)

theorem retained {u : Cut} {a : Box d} (h : a∈crop u B) :
    ∃ b∈B, shows u b.1=1 ∧ b.2=a := by
  induction B with
  | nil => simp [crop] at h
  | cons b B ih =>
    rw [crop] at h
    split at h
    · rename_i hx
      rcases List.mem_cons.mp h with he|ht
      · exact ⟨b,List.mem_cons_self,hx,he.symm⟩
      obtain ⟨c,hc,hy⟩ := ih ht
      exact ⟨c,List.mem_cons_of_mem _ hc,hy⟩
    obtain ⟨c,hc,hy⟩ := ih h
    exact ⟨c,List.mem_cons_of_mem _ hc,hy⟩

theorem reduced (h : Drawn V S) (u : Cut) :
    Drawn (descend u V) (cutSheets u S) := by
  intro C hc hn
  obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hc
  obtain ⟨e,he,hm⟩ := h B hb (fun hz => hn (by simp [hz,crop]))
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨b,hb',hs,_⟩ := retained ha
  refine ⟨e.2,cut_mem.mpr ⟨e,he,marked_head (hm b hb') hs,rfl⟩,?_⟩
  intro y hy
  obtain ⟨c,hc',_,rfl⟩ := retained hy
  exact (hm c hc').2

end Ternary.Coot
