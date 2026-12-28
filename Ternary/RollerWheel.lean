import Ternary.RollerPacking

/-! Four groups on four cyclic edges attain the full additive bound. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

def arc0 : List (Box 4) :=
  [(.one 0,.omitOne 0,.omitOne 0,.omitOne 0,()),
   (.one 0,.omitOne 1,.omitOne 0,.omitOne 0,()),
   (.one 0,.omitOne 2,.omitOne 0,.omitOne 0,())]

def arc1 : List (Box 4) :=
  [(.omitOne 0,.one 0,.omitOne 0,.omitOne 0,()),
   (.omitOne 0,.one 0,.omitOne 1,.omitOne 0,()),
   (.omitOne 0,.one 0,.omitOne 2,.omitOne 0,())]

def arc2 : List (Box 4) :=
  [(.omitOne 0,.omitOne 0,.one 0,.omitOne 0,()),
   (.omitOne 0,.omitOne 0,.one 0,.omitOne 1,()),
   (.omitOne 0,.omitOne 0,.one 0,.omitOne 2,())]

def arc3 : List (Box 4) :=
  [(.omitOne 0,.omitOne 0,.omitOne 0,.one 0,()),
   (.omitOne 1,.omitOne 0,.omitOne 0,.one 0,()),
   (.omitOne 2,.omitOne 0,.omitOne 0,.one 0,())]

def arcs := [arc0,arc1,arc2,arc3]
def cells : List (Box 4) :=
  [(.omitOne 0,.omitOne 0,.omitOne 0,.omitOne 0,()),
   (.one 0,.omitOne 0,.one 0,.omitOne 0,()),
   (.omitOne 0,.one 0,.omitOne 0,.one 0,()),
   (.one 0,.one 0,.one 0,.omitOne 0,()),
   (.one 0,.one 0,.omitOne 0,.one 0,()),
   (.one 0,.omitOne 0,.one 0,.one 0,()),
   (.omitOne 0,.one 0,.one 0,.one 0,()),
   (.one 0,.one 0,.one 0,.one 0,())]
def heads4 := [pattern false true true true,
  pattern true false true true,
  pattern true true false true,
  pattern true true true false]

theorem wheel : DawnMix.Mixed arcs.flatten cells := by
  rintro ⟨a,b,c,d,⟨⟩⟩
  revert a b c d
  decide +kernel

theorem wheels (C) (hc : C∈arcs) : Twice C := by
  simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> rintro ⟨a,b,c,d,⟨⟩⟩ <;>
    revert a b c d <;> decide +kernel

theorem attached : Tags heads4 arcs := by
  intro C hc _
  simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · refine ⟨pattern false true true true,by simp [heads4],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  · refine ⟨pattern true false true true,by simp [heads4],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  · refine ⟨pattern true true false true,by simp [heads4],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  · refine ⟨pattern true true true false,by simp [heads4],?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨rfl,rfl,rfl,rfl,trivial⟩
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem wheel_bound :
    2^4+groups arcs≤arcs.flatten.length+cells.length ∧
      arcs.flatten.length+cells.length=2^4+4 ∧ groups arcs=4 :=
  ⟨four_templates wheel (fun _ h => even (wheels _ h)) attached (by decide),
    by decide +kernel⟩

end Ternary.Roller
