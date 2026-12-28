import Ternary.OilbirdWarm

/-! A physical four-dimensional example requiring three incompatible templates. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def cross4 : List (Box 4) :=
  [(.omitOne 0,.omitOne 2,.omitOne 0,.omitOne 1,()),
   (.omitOne 1,.omitOne 0,.omitOne 0,.omitOne 1,()),
   (.omitOne 2,.omitOne 0,.omitOne 0,.omitOne 1,()),
   (.omitOne 0,.omitOne 1,.omitOne 0,.omitOne 2,()),
   (.omitOne 0,.omitOne 1,.omitOne 1,.omitOne 0,()),
   (.omitOne 0,.omitOne 1,.omitOne 2,.omitOne 0,())]

def west4 : List (Box 4) :=
  [(.omitOne 0,.omitOne 1,.one 0,.one 0,()),
   (.omitOne 0,.omitOne 2,.one 0,.one 0,()),
   (.omitOne 1,.omitOne 0,.one 0,.one 0,()),
   (.omitOne 2,.omitOne 0,.one 0,.one 0,())]

def east4 : List (Box 4) :=
  [(.one 0,.one 0,.omitOne 0,.omitOne 1,()),
   (.one 0,.one 0,.omitOne 0,.omitOne 2,()),
   (.one 0,.one 0,.omitOne 1,.omitOne 0,()),
   (.one 0,.one 0,.omitOne 2,.omitOne 0,())]

def tiles4 : List (Box 4) :=
  [(.one 0,.one 0,.one 0,.one 0,()),
   (.one 0,.omitOne 0,.one 0,.omitOne 0,()),
   (.one 0,.omitOne 0,.omitOne 0,.one 1,()),
   (.omitOne 0,.one 1,.one 0,.omitOne 0,()),
   (.omitOne 0,.one 1,.omitOne 0,.one 1,())]

def islands4 := [cross4, west4, east4]

theorem actual : DawnMix.Mixed islands4.flatten tiles4 := by
  rintro ⟨a,b,c,d,⟨⟩⟩
  revert a b c d
  decide +kernel

theorem components (C) (h : C∈islands4) : Twice C := by
  simp only [islands4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> rintro ⟨a,b,c,d,⟨⟩⟩ <;>
    revert a b c d <;> decide +kernel

end Ternary.Oilbird
