import Ternary.DawnInsert
import Ternary.Wall

/-! A four-coordinate all-pair partial double cover and its puncture. -/
namespace Ternary.Elm
open Lower Cycle CometCore Dawn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Wall Lift SupportCode

def Pure {d : Nat} (L : List (Box d)) := ∀ b ∈ L, AllPair b

def vertex : Box 4 := (.omitOne 1,.omitOne 1,.omitOne 1,.omitOne 0,())
def petals : List (Box 4) :=
  [(.omitOne 0,.omitOne 0,.omitOne 1,.omitOne 1,()),
   (.omitOne 2,.omitOne 0,.omitOne 0,.omitOne 0,()),
   (.omitOne 1,.omitOne 2,.omitOne 0,.omitOne 1,()),
   (.omitOne 2,.omitOne 1,.omitOne 2,.omitOne 1,()),
   (.omitOne 0,.omitOne 2,.omitOne 2,.omitOne 0,()),
   (.omitOne 0,.omitOne 1,.omitOne 0,.omitOne 2,()),
   (.omitOne 2,.omitOne 2,.omitOne 1,.omitOne 2,()),
   (.omitOne 1,.omitOne 0,.omitOne 2,.omitOne 2,())]

theorem pureNine : Pure (vertex :: petals) := by
  intro b h
  repeat' (first | exact True.intro | exact False.elim (List.not_mem_nil h) | rcases List.mem_cons.mp h with rfl|h)

theorem affine : Twice (vertex :: petals) := by
  rintro ⟨a,b,c,d,⟨⟩⟩
  revert a b c d; decide +kernel

theorem eight : Rooted petals [vertex] := by
  refine ⟨by decide,?_,?_⟩ <;> intro t <;> have a := affine t <;>
    have b := hitBit vertex t <;>
    change hit vertex t + tally petals t = 0 ∨ hit vertex t + tally petals t = 2 at a
  · omega
  · rw [show tally [vertex] t = hit vertex t by simp [tally]];omega

theorem petalsCost : bill petals = 128 := by decide +kernel

end Ternary.Elm
