import Ternary.SungrebePattern

/-! Identical singleton patterns give either containment or a clash. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

def Clash (a b : Sheet (d+1)) :=
  ∃ i j, a.1=some (.one i) ∧ b.1=some (.one j) ∧ i≠j

theorem single_cut {a b : Sheet (d+1)} {u : Cut} (h : Aligned a b)
    (hx : ¬Clash a b) (hb : admits u b.1=1) : admits u (widen a).1=1 := by
  simp only [widen]
  split
  · rename_i h1
    obtain ⟨i,hi⟩ := pinned h1
    obtain ⟨j,hj⟩ := pinned (h.1.symm.trans h1)
    have he : i=j := Classical.byContradiction (fun hn => hx ⟨i,j,hi,hj,hn⟩)
    rwa [hi,he,←hj]
  rename_i h1
  exact broaden (fun ht => h1 (h.1.trans ht)) hb

theorem alternative {a b : Sheet (d+1)} (h : Aligned a b) :
    (∀ w, Inside b w → Inside (widen a) w) ∨
    ∃ r : Motion (d+1), Stable r ∧ Clash (r.tag a) (r.tag b) := by
  induction d with
  | zero =>
    by_cases hx : Clash a b
    · exact .inr ⟨still _,idle _,hx⟩
    exact .inl (fun _ hw => ⟨single_cut h hx hw.1,trivial⟩)
  | succ d ih =>
    by_cases hx : Clash a b
    · exact .inr ⟨still _,idle _,hx⟩
    rcases ih h.2 with hh|⟨r,hr,hi⟩
    · exact .inl (fun _ hw => ⟨single_cut h hx hw.1,hh _ hw.2⟩)
    exact .inr ⟨_,precede hr,hi⟩

def Uniform (R : List (Sheet d)) := ∀ a∈R, ∀ b∈R, Aligned a b
def Oppose (Q : List (Sheet (d+1))) := ∃ a∈Q, ∃ b∈Q, Clash a b
def Split (Q : List (Sheet (d+1))) :=
  (∃ a∈Q, admits none a.1=1) ∧ ∃ b∈Q, admits none b.1=0
def Twins (R : List (Sheet d)) := ∃ e f U, R=e::f::U ∧ Aligned e f

theorem split_or_uniform (Q : List (Sheet (d+1))) :
    (∃ r : Motion (d+1), Direct r ∧ Split (Q.map r.tag)) ∨ Uniform Q := by
  by_cases h : ∃ a∈Q, ∃ b∈Q, ¬ Aligned a b
  · obtain ⟨a,ha,b,hb,hn⟩ := h
    obtain ⟨r,hr,hd⟩ := difference hn
    have ma := List.mem_map_of_mem (f:=r.tag) ha
    have mb := List.mem_map_of_mem (f:=r.tag) hb
    refine .inl ⟨r,hr.1,?_⟩
    have h1 := admits_bit none (r.tag a).1
    have h2 := admits_bit none (r.tag b).1
    by_cases hf : admits none (r.tag a).1=1
    · exact ⟨⟨_,ma,hf⟩,⟨_,mb,by omega⟩⟩
    exact ⟨⟨_,mb,by omega⟩,⟨_,ma,by omega⟩⟩
  exact .inr (fun a ha b hb => Classical.byContradiction
    (fun hn => h ⟨a,ha,b,hb,hn⟩))

end Ternary.Sungrebe
