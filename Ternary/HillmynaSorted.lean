import Ternary.PetroniaPivot

/-! The two-unit estimate for lists that separate by label. -/
namespace Ternary.Hillmyna
open Lower Chart
set_option maxHeartbeats 2720000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid Petronia
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem tagged (hp : L.Perm A.flatten) (hh : ∀ C∈A, OneLabel C)
    (hd : Uses L T) : Drawn A (T.map widen) := by
  intro C hc hn
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨e,he,hm⟩ := hd b (hp.mem_iff.mpr (List.mem_flatten.mpr ⟨_,hc,hb⟩))
  obtain ⟨f,hf⟩ := (hh C hc).2
  refine ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
  intro c h'
  rw [←normalize hm,hf _ hb,←hf _ h']
  exact own _

theorem separate (hs : Petronia.Sorted L) (hd : Uses L T) (ht : Filled [L] M [])
    (hk : T.length≤5) (hm : Many L) : 2^d+2≤L.length+M.length := by
  obtain ⟨A,hp,hg,hh⟩ := hs
  have hu := tagged hp hh hd
  have hn := group_debit hp hu hm
  have hf := passes hp hg ht
  have hl := hp.length_eq
  rw [flatten_count] at hl
  by_cases ha : groups A≤4
  · obtain ⟨W,hw,ht'⟩ := Roller.collect (C:=T.map widen) (A:=A) hu
    have he := four_budget d (x:=0) hg (show Drawn A W from hw) hf (by simp;omega)
      (by simp [Enough])
    unfold Price size at he
    rw [List.length_nil] at he
    omega
  have he := Roller.five_cold _ (simple T) (by simpa using hk) hg hu (fun _ h => h) hf
  unfold size at he
  rw [List.length_nil] at he
  omega

end Ternary.Hillmyna
