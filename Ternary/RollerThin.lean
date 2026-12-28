import Ternary.RollerLimit

/-! An exact charge for free warm permissions after deduplication. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

/-- Keep one copy of each sheet. Extra cost can be bounded by the
number of permitted free warm labels, rather than by one. -/
theorem thin (W : List (Sheet j)) :
    ∃ Q : List (Sheet j), Q.Nodup ∧ (∀ e, e∈Q ↔ e∈W) := by
  induction W with
  | nil => exact ⟨[],by simp⟩
  | cons e W ih =>
    obtain ⟨Q,hq,hm⟩ := ih
    by_cases t : e∈Q
    · refine ⟨Q,hq,fun f => ?_⟩
      rw [List.mem_cons,←hm]
      exact ⟨.inr,fun h => h.elim (fun g => g.symm ▸ t) id⟩
    exact ⟨e::Q,List.nodup_cons.mpr ⟨t,hq⟩,by simp only [List.mem_cons,hm,implies_true]⟩

def openCount (R : List (Sheet (j+1))) := total R extra

theorem open_le {Q : List (Sheet (j+1))} (h : Q.Nodup) (hs : Q ⊆ R) :
    openCount Q≤openCount R := by
  let p (e : Sheet (j+1)) := decide (e.1=none)
  have hlen (E : List (Sheet (j+1))) : openCount E=(E.filter p).length := by
    unfold openCount
    induction E with
    | nil => rfl
    | cons e E ih =>
      by_cases hh : e.1=none <;> simp [extra,hh,ih,p,Nat.add_comm]
  rw [hlen,hlen]
  have q : (Q.filter p).Nodup := (List.filter_sublist (p:=p) (l:=Q)).nodup h
  apply List.Nodup.length_le_of_subset q
  intro e he
  obtain ⟨u,v⟩ := List.mem_filter.mp he
  exact List.mem_filter.mpr ⟨hs u,v⟩

theorem trim_bound {Q : List (Sheet (j+1))} (h : Q ⊆ R) :
    ∃ D : List (Sheet (j+1)), (∀ e, e∈D ↔ e∈Q) ∧
    Greylag.four (fun u => (cutSheets u D).length) ≤ 2*Q.length+openCount R := by
  obtain ⟨D,hd,hm⟩ := thin Q
  have hs : D ⊆ Q := fun e he => (hm e).mp he
  have ht := hd.length_le_of_subset hs
  have hu := open_le (R:=R) hd (fun _ x => h (hs x))
  unfold openCount at hu ⊢
  exact ⟨D,hm,by rw [sheet_total];omega⟩

end Ternary.Roller
