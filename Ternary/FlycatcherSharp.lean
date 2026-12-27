import Ternary.FlycatcherOverlap

/-! Three ordinary components on incomparable heads, with equality. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def red : List (Box 3) :=
  [(.omitOne 0,.one 0,.one 0,()),(.omitOne 1,.one 0,.one 0,()),(.omitOne 2,.one 0,.one 0,())]

def blue : List (Box 3) :=
  [(.one 0,.omitOne 0,.omitOne 0,()),(.one 0,.omitOne 1,.omitOne 0,()),
   (.one 0,.omitOne 2,.omitOne 0,())]

def gold : List (Box 3) :=
  [(.omitOne 0,.omitOne 0,.omitOne 0,()),(.omitOne 0,.omitOne 0,.omitOne 1,()),
   (.omitOne 0,.omitOne 0,.omitOne 2,())]

def sample : List (List (Box 3)) := [red,blue,gold]

def rest : List (Box 3) := [(.one 0,.omitOne 0,.one 0,()),(.omitOne 0,.one 0,.omitOne 0,())]

def redForm : Sheet 3 := (none,some (.one 0),some (.one 0),())
def blueForm : Sheet 3 := (some (.one 0),none,some (.omitOne 0),())
def goldForm : Sheet 3 := (some (.omitOne 0),some (.omitOne 0),none,())

def forms : List (Sheet 3) := [redForm,blueForm,goldForm]

theorem sample_mixed : DawnMix.Mixed sample.flatten rest := by
  rintro ⟨a,b,c,⟨⟩⟩
  revert a b c
  decide +kernel

theorem sample_solid : Solid sample := by
  intro C hc
  apply even
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl <;> rintro ⟨a,b,c,⟨⟩⟩ <;> revert a b c <;> decide +kernel

theorem sample_agrees : ∀ e∈forms, ∀ f∈forms, Agree false e false f := by
  simp only [forms,List.forall_mem_cons,←test_iff]
  decide +kernel

theorem sample_fits : ∀ C∈sample, ∃ e∈forms, ∀ b∈C, Matches e b := by
  intro C hc
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact ⟨redForm,by simp [forms],by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h1
      · exact ⟨rfl,rfl,rfl,trivial⟩
      rcases List.mem_cons.mp h1 with rfl|h2
      · exact ⟨rfl,rfl,rfl,trivial⟩
      rcases List.mem_cons.mp h2 with rfl|h3
      · exact ⟨rfl,rfl,rfl,trivial⟩
      cases h3⟩
  · exact ⟨blueForm,by simp [forms],by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h1
      · exact ⟨rfl,rfl,rfl,trivial⟩
      rcases List.mem_cons.mp h1 with rfl|h2
      · exact ⟨rfl,rfl,rfl,trivial⟩
      rcases List.mem_cons.mp h2 with rfl|h3
      · exact ⟨rfl,rfl,rfl,trivial⟩
      cases h3⟩
  exact ⟨goldForm,by simp [forms],by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h1
      · exact ⟨rfl,rfl,rfl,trivial⟩
      rcases List.mem_cons.mp h1 with rfl|h2
      · exact ⟨rfl,rfl,rfl,trivial⟩
      rcases List.mem_cons.mp h2 with rfl|h3
      · exact ⟨rfl,rfl,rfl,trivial⟩
      cases h3⟩

theorem sharp : 2^3 + groups sample ≤ sample.flatten.length+rest.length ∧
    sample.flatten.length+rest.length=2^3+groups sample ∧ groups sample=3 :=
  ⟨templates (X:=fun e => e∈forms) sample_mixed sample_solid sample_agrees sample_fits,
   by decide +kernel⟩

end Ternary.Flycatcher
