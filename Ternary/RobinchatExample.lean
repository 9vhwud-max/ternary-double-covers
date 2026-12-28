import Ternary.RobinchatUnassigned

/-! The four labels can be necessary and need not be separately even. -/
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

def cross : List (Box 2) := [
  (.one 0,.omitOne 2,()), (.one 1,.omitOne 2,()),
  (.omitOne 2,.one 0,()), (.omitOne 2,.one 1,())]

def rest : List (Box 2) :=
  [(.one 2,.one 2,()),(.one 2,.omitOne 2,()),(.omitOne 2,.one 2,())]

theorem grid : DawnMix.Mixed cross rest ∧ Uses cross (cross.map label) := by
  constructor
  · rintro ⟨u,v,⟨⟩⟩
    revert u v
    decide +kernel
  exact fun b hb => ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,own _⟩

theorem needed {T : List (Sheet 2)} (h : Uses cross T) : 4≤T.length := by
  have hn : (cross.map label).Nodup := by
    change List.Nodup (α:=Option Side × Option Side × Unit)
      [(some (.one 0),none,()),(some (.one 1),none,()),(none,some (.one 0),()),(none,some (.one 1),())]
    decide
  have hs : cross.map label ⊆ T.map widen := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,hm⟩ := h _ hb
    exact List.mem_map.mpr ⟨_,ht,(normalize hm).symm⟩
  have hh := hn.length_le_of_subset hs
  rw [List.length_map,List.length_map] at hh
  exact hh

theorem incompatible : ∃ b∈cross, ∃ c∈cross, Meet b c ∧ label b≠label c := by
  refine ⟨(.one 0,.omitOne 2,()),List.mem_cons_self,(.omitOne 2,.one 0,()),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),⟨(0,0,()),rfl,rfl⟩,?_⟩
  intro he
  have hi : some (Side.one 0)=none := congrArg (fun e : Sheet 2 => e.1) he
  cases hi

end Ternary.Robinchat
