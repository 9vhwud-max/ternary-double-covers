import Ternary.CootPivot

/-! Putting a singleton sheet slot first when one exists. -/
namespace Ternary.Coot
open Lower Chart
set_option maxHeartbeats 2650000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}

def move (r : Motion d) (A : List (List (Box d))) := A.map (List.map r.box)

theorem accounts (r : Motion d) (A : List (List (Box d))) (M : List (Box d)) :
    groups (move r A)=groups A ∧ size (move r A) (M.map r.box)=size A M := by
  simp [groups,size,move,total,Function.comp_def,flag_move]

theorem transported (r : Motion d) (hr : Direct r) (h : Drawn A T)
    (hs : Solid A) (hp : Filled A M R) :
    Drawn (move r A) (T.map r.tag) ∧ Solid (move r A) ∧
      Filled (move r A) (M.map r.box) (R.map r.tag) := by
  refine ⟨?_,?_,?_⟩
  · intro C hc hn
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨e,he,hm⟩ := h D hd (fun hz => hn (by simp [hz]))
    exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,tail_form r hm⟩
  · intro C hc
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hc
    exact even_move r (hs D hd)
  intro w
  have marks (C : List (Box d)) : total (C.map r.box) (mark w) = total C (mark (r.wd w)) := by
    have hfun : mark w ∘ r.box = mark (r.wd w) := by funext b; simp [mark,r.area]
    simp [total,hfun]
  rcases hp (r.wd w) with ⟨e,he,hw⟩|⟨C,hc,ha⟩|ha
  · exact .inl ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,hr _ _ hw⟩
  · refine .inr (.inl ⟨_,List.mem_map.mpr ⟨C,hc,rfl⟩,?_⟩)
    unfold Active; rw [marks]
    simpa [Active,bit,total,Function.comp_def,r.area] using ha
  right; right
  rwa [marks]

def Ready (Q : List (Sheet (d+1))) := Q.length≤1 ∨ ∃ e∈Q, ∃ a, e.1=some (.one a)

theorem arrange_first (Q : List (Sheet (d+1))) :
    ∃ (r : Motion (d+1)) (U : List (Sheet (d+1))),
      Direct r ∧ Ready U ∧ U.length≤Q.length ∧
      ∀ w, Omit (Q.map r.tag) w → Omit U w := by
  by_cases hx : ∀ e∈Q, ∀ w, Inside e w → Inside (wide (d+1)) w
  · by_cases he : Q=[]
    · subst Q
      exact ⟨still _,[],fun _ _ h => h,.inl (Nat.zero_le _),Nat.le_refl _,fun _ h => h⟩
    refine ⟨still _,[wide _],fun _ _ h => h,.inl (Nat.le_refl _),
      List.length_pos_iff.mpr he,?_⟩
    rintro w ⟨e,he,hp⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact ⟨_,List.mem_cons_self,hx t ht w hp⟩
  have ex : ∃ e∈Q, ¬∀ w, Inside e w → Inside (wide (d+1)) w := by
    exact Classical.byContradiction (fun hn => hx (fun e he =>
      Classical.byContradiction (fun hh => hn ⟨e,he,hh⟩)))
  obtain ⟨e,he,hn⟩ := ex
  obtain ⟨r,hr,ha⟩ := (under_or_initial e).resolve_left hn
  exact ⟨r,Q.map r.tag,hr,.inr ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,ha⟩,
    by simp,fun _ h => h⟩

end Ternary.Coot
