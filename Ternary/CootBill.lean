import Ternary.CootSlots

/-! Bounding each issued bill in two different ways. -/
namespace Ternary.Coot
open Lower Chart
set_option maxHeartbeats 2650000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}

/-- Even if many groups reuse a template, the new sheets can be charged
both to the actual extra live children and to the lost template slots. -/
theorem exchange_bill (hs : Solid V) (h : Drawn V S) :
    ∃ F : List (Sheet d), Issue V F ∧ (cutSheets none S).length+F.length≤S.length := by
  have hw (B) (hb : B∈V) : OneSheet B (fun f => f∈spare S) := by
    by_cases hn : B=[]
    · subst B
      left
      intro w ht
      obtain ⟨b,hb,_⟩ := ht 0
      cases hb
    obtain ⟨e,he,hm⟩ := h B hb hn
    exact template_shield hm (spare_slot he)
  obtain ⟨F,hi,hf⟩ := pay_new (Z:=fun e => e∈spare S) hs
    (fun B hb => one_shield (hw B hb) (fun _ ht => ht))
  have ⟨he,hn⟩ := slot_count S
  by_cases he' : F.length≤(spare S).length
  · exact ⟨F,hi,by omega⟩
  refine ⟨spare S,⟨?_,?_⟩,by omega⟩
  · intro w hw
    obtain ⟨e,he,hp⟩ := hi.1 w hw
    exact ⟨_,hf e he,hp⟩
  have := hi.2
  omega

theorem children_fit {F : List (Sheet d)}
    (hh : (cutSheets none S).length+F.length≤S.length) (Q : List (Sheet (d+1))) (u : Cut) :
    (cutSheets u S).length+(child Q F u).length≤S.length+Q.length := by
  have ht := cut_bound Q u
  cases u with
  | none => simp [Flycatcher.child]; omega
  | some v =>
    have := cut_bound S (some v)
    simp [Flycatcher.child]; omega

theorem bound_star {F : List (Sheet d)}
    (hh : (cutSheets none S).length+F.length≤S.length) (Q : List (Sheet (d+1))) :
    (child Q F none).length+total Q extra ≤ S.length+Q.length := by
  have := (slot_count Q).2
  simp [Flycatcher.child]
  omega

end Ternary.Coot
