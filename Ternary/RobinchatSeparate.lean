import Ternary.RobinchatExample

/-! The example cannot be partitioned into individually even templates. -/
namespace Ternary.Robinchat
open Lower Chart
set_option maxHeartbeats 2680000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

/-- No permutation of the occurrences makes the older grouped
hypothesis applicable, even with arbitrarily many templates. -/
theorem not_grouped {A : List (List (Box 2))} {T : List (Sheet 2)}
    (hp : cross.Perm A.flatten) (hs : Solid A) (hd : Drawn A T) : False := by
  obtain ⟨b,hb,c,hc,hm,hne⟩ := incompatible
  have ht : DawnMix.Mixed A.flatten rest := by
    intro z
    rw [←Rosefinch.perm_hit hp]
    exact grid.1 z
  have hg (C) (hc : C∈A) : OneLabel C ∨ C=[] := by
    by_cases hn : C=[]
    · exact .inr hn
    obtain ⟨e,he,hh⟩ := hd C hc hn
    exact .inl ⟨hn,widen e,fun b hb => normalize (hh _ hb)⟩
  let V := A.filter (fun C => !(C.isEmpty))
  have hv : V.flatten=A.flatten := by
    clear ht hp hd hs hg
    unfold V
    induction A with
    | nil => rfl
    | cons C A ih =>
      cases C <;> simp [ih]
  have ha {C} (u : C∈V) := (List.mem_filter.mp u).1
  have hn (C) (u : C∈V) : OneLabel C := by
    apply (hg C (ha u)).resolve_right
    intro hz
    subst C
    simp [V] at u
  rw [←hv] at hp
  apply hne
  exact class_pair hn (fun _ hu => Rosefinch.all_twice ht hs (ha hu))
    (fun z => by rw [hv]; have := ht z;omega)
    (hp.mem_iff.mp hb) (hp.mem_iff.mp hc) hm

end Ternary.Robinchat
