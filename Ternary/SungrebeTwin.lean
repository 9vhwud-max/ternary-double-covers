import Ternary.SungrebeClash

/-! Passing the two equal singleton patterns to the star. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

theorem together (hu : Uniform Q) (hne : Q≠[]) :
    (∃ r : Motion (d+1), Direct r ∧ Uniform (Q.map r.tag) ∧ Oppose (Q.map r.tag)) ∨
    ∃ t : Sheet (d+1), ∀ w, Omit Q w → Omit [t] w := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hne
  by_cases h : ∃ b∈Q, ¬∀ w, Inside b w → Inside (widen a) w
  · obtain ⟨b,hb,hn⟩ := h
    obtain ⟨r,hr,hk⟩ := (alternative (hu a ha b hb)).resolve_left hn
    refine .inl ⟨r,hr.1,?_,_,List.mem_map.mpr ⟨a,ha,rfl⟩,
      _,List.mem_map.mpr ⟨b,hb,rfl⟩,hk⟩
    intro e he f hf
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hf
    exact hr.2 _ _ (hu u hu' v hv')
  right
  refine ⟨widen a,?_⟩
  rintro w ⟨b,hb,hw⟩
  have hh : ∀ z, Inside b z → Inside (widen a) z :=
    Classical.byContradiction (fun hn => h ⟨b,hb,hn⟩)
  exact ⟨_,List.mem_cons_self,hh _ hw⟩

theorem two_outcomes (h : Twins Q) :
    (∃ r : Motion (d+1), Direct r ∧ Oppose (Q.map r.tag)) ∨
    ∃ U : List (Sheet (d+1)), U.length+1=Q.length ∧ ∀ w, Omit Q w → Omit U w := by
  obtain ⟨e,f,W,rfl,hm⟩ := h
  rcases alternative hm with he|⟨r,hr,hc⟩
  · right
    refine ⟨widen e::W,by simp,?_⟩
    rintro w ⟨t,ht,hw⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,List.mem_cons_self,larger _ _ hw⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,List.mem_cons_self,he _ hw⟩
    exact ⟨_,List.mem_cons_of_mem _ ht,hw⟩
  exact .inl ⟨r,hr.1,_,List.mem_map.mpr ⟨e,by simp,rfl⟩,
    _,List.mem_map.mpr ⟨f,by simp,rfl⟩,hc⟩

theorem star_one : ∀ v, admits none (some (.one v))=1 := by decide

theorem all_pinned (hu : Uniform Q) (ho : Oppose Q) (e) (he : e∈Q) :
    admits none e.1=1 := by
  obtain ⟨a,ha,b,_,i,_,hi,_⟩ := ho
  rw [(hu e he a ha).1,hi]
  exact star_one i

theorem twins_next {F : List (Sheet d)} (hu : Uniform Q) (ho : Oppose Q)
    (hq : 2≤Q.length) : Twins (child Q F none) := by
  have hs := all_pinned hu ho
  cases Q with
  | nil => simp at hq
  | cons a Q =>
    cases Q with
    | nil => simp at hq
    | cons b Q =>
      have ha : a∈a::b::Q := List.mem_cons_self
      have hb : b∈a::b::Q := by simp
      have hh := (hu a ha b hb).2
      simp [Flycatcher.child,cutSheets,hs a ha,hs b hb]
      exact ⟨_,_,_,rfl,hh⟩

end Ternary.Sungrebe
