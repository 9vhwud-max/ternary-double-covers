import Ternary.FlycatcherColours

/-! Two new exceptions are affordable if a singleton side survives. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def Shield (B : List (Box (j+1))) (Z : Sheet j → Prop) :=
  ∃ F : List (Sheet j), F.length ≤ 1+Greylag.live (crop none B) ∧
     (∀ e∈F, Z e) ∧ ∀ w, Triple B w → Omit F w

theorem three_children {w : Window j} (h : Triple B w) :
    2*Greylag.live B+1+Greylag.live (crop none B) ≤
      Greylag.four (fun u => Greylag.live (crop u B)) := by
  have pos (a : Fin 3) : 1 ≤ Greylag.live (crop (some a) B) := by
    have hex : ∀ z : Fin 3, ∃ t, shows (some z) (Side.omitOne t)=1 := by decide
    obtain ⟨t,ht⟩ := hex a
    obtain ⟨b,hb,he,_⟩ := h t
    have := crop_shows hb (some a)
    rwa [he,ht] at this
  have hh : Greylag.live B ≤ 1 := by unfold Greylag.live; split <;> decide
  have ha := pos 0
  have hb := pos 1
  have hc := pos 2
  simp only [Greylag.four]
  omega

theorem reimburse {Z : Sheet j → Prop} (h : Shield B Z) :
    ∃ F : List (Sheet j), (∀ e∈F, Z e) ∧ (∀ w, Triple B w → Omit F w) ∧
      2*Greylag.live B+F.length ≤ Greylag.four (fun u => Greylag.live (crop u B)) := by
  by_cases hp : ∃ w, Triple B w
  · obtain ⟨w,hw⟩ := hp
    obtain ⟨F,hf,hz,ho⟩ := h
    have := three_children hw
    exact ⟨F,hz,ho,by omega⟩
  exact ⟨[],by simp,fun w hw => False.elim (hp ⟨w,hw⟩),crop_live B⟩

theorem invoices {Z : Sheet j → Prop} (h : ∀ B∈V, Shield B Z) :
    ∃ F : List (Sheet j), (∀ e∈F, Z e) ∧ (∀ B∈V, ∀ w, Triple B w → Omit F w) ∧
       2*groups V+F.length ≤ Greylag.four (fun u => groups (descend u V)) := by
  rw [group_sum]
  unfold groups
  induction V with
  | nil => exact ⟨[],by simp,by simp,Nat.le_refl _⟩
  | cons B V ih =>
    obtain ⟨F,hf,hw,hs⟩ := reimburse (h B List.mem_cons_self)
    obtain ⟨G,hg,hv,ht⟩ := ih (fun D hd => h D (List.mem_cons_of_mem _ hd))
    refine ⟨F++G,?_,?_,?_⟩
    · intro e he
      exact (List.mem_append.mp he).elim (hf e) (hg e)
    · intro C hC w hp
      rcases List.mem_cons.mp hC with e|e
      · subst C
        obtain ⟨t,hm,hi⟩ := hw w hp
        exact ⟨t,List.mem_append_left _ hm,hi⟩
      obtain ⟨t,hm,hi⟩ := hv C e w hp
      exact ⟨t,List.mem_append_right _ hm,hi⟩
    · rw [total_cons,total_cons,List.length_append]
      omega

theorem pay_new {Z : Sheet j → Prop} (he : Solid V) (h : ∀ B∈V, Shield B Z) :
    ∃ F : List (Sheet j), Issue V F ∧ ∀ e∈F, Z e := by
  obtain ⟨F,hf,hw,hs⟩ := invoices h
  refine ⟨F,⟨?_,hs⟩,hf⟩
  rintro w ⟨⟨B,hb,hc⟩,hp⟩
  exact hw B hb w (all_colours (he _ hb) hc
    (fun ha => hp ⟨_,List.mem_map.mpr ⟨B,hb,rfl⟩,ha⟩))

end Ternary.Flycatcher
