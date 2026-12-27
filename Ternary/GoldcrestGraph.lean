import Ternary.GoldcrestClique

/-! An exact dichotomy for the ordinary intersection graph. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem meet_swap {b c : Box j} (h : Meet b c) : Meet c b := by
  obtain ⟨x,hb,hc⟩ := h
  exact ⟨x,hc,hb⟩

theorem meet_self (b : Box j) : Meet b b := by
  induction j with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ j ih =>
    obtain ⟨x,hx,_⟩ := ih b.2
    have h : ∀ s : Side, ∃ i, s.hit i=1 := by
      intro s;cases s <;> rename_i v <;> revert v <;> decide
    obtain ⟨i,hi⟩ := h b.1
    exact ⟨(i,x),by simp [hit,hx,hi],by simp [hit,hx,hi]⟩

theorem cut_list (L : List (Box j)) (p : Box j → Bool) :
    let C := L.filter p
    let D := L.filter (fun b => !(p b))
    C.length+D.length=L.length ∧ ∀ x, tally C x+tally D x=tally L x := by
  induction L with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons b L ih =>
    obtain ⟨hl,ht⟩ := ih
    simp only
    cases e : p b <;> simp [e,tally_head] <;> constructor
    all_goals first | omega | (intro x; have := ht x;omega)

def Fork (L : List (Box j)) := ∃ b∈L, ∃ c∈L, ∃ a∈L,
  Meet b c ∧ Meet c a ∧ ¬Meet b a

def Scattered (L : List (Box j)) := ∃ b∈L, ∃ c∈L, ∃ a∈L,
  ¬Meet b c ∧ ¬Meet c a ∧ ¬Meet b a

theorem partition (hf : ¬Fork L) (hs : ¬Scattered L) (b : Box j) (hb : b∈L) :
    ∃ C D : List (Box j), AllMeet C ∧ AllMeet D ∧ Apart C D ∧ C≠[] ∧
      C.length+D.length=L.length ∧ ∀ x, tally (C++D) x=tally L x := by
  classical
  have trans (u) (hu : u∈L) (v) (hv : v∈L) (w) (hw : w∈L)
      (p : Meet u v) (q : Meet v w) : Meet u w := by
    exact Classical.byContradiction (fun hn => hf ⟨u,hu,v,hv,w,hw,p,q,hn⟩)
  let p := fun x => decide (Meet b x)
  let C := L.filter p
  let D := L.filter (fun c => !(p c))
  have left (c) : c∈C ↔ c∈L ∧ Meet b c := by simp [C,p]
  have right (c) : c∈D ↔ c∈L ∧ ¬Meet b c := by simp [D,p]
  obtain ⟨hl,ht⟩ := cut_list L p
  refine ⟨C,D,?_,?_,?_,?_,hl,fun x => (joined C D x).trans (ht x)⟩
  · intro u hu v hv
    have h := (left _).mp hu
    have w := (left _).mp hv
    exact trans u h.1 b hb v w.1 (meet_swap h.2) w.2
  · intro u hu v hv
    have h := (right _).mp hu
    have w := (right _).mp hv
    exact Classical.byContradiction
      (fun hn => hs ⟨b,hb,u,h.1,v,w.1,h.2,hn,w.2⟩)
  · intro u hu v hv h
    have a := (left _).mp hu
    have t := (right _).mp hv
    exact t.2 (trans b hb u a.1 v t.1 a.2 h)
  exact List.ne_nil_of_mem ((left _).mpr ⟨hb,meet_self _⟩)

end Ternary.Goldcrest
