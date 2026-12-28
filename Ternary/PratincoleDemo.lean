import Ternary.PratincoleCompute

/-! A physical row of lost suffixes with all four final cuts. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def split3 (x y : Side) : List (Box 3) :=
  [(x,y,.one 0,()),(x,y,.one 1,()),(x,y,.one 2,())]

def split2 (x y : Side) : List (Box 3) :=
  [(x,y,.one 0,()),(x,y,.omitOne 0,())]

def demo : List (Box 3) :=
  split3 (.omitOne 0) (.omitOne 2) ++ split3 (.omitOne 1) (.omitOne 2) ++
  split3 (.omitOne 2) (.omitOne 1) ++ split2 (.one 0) (.omitOne 0) ++
  split2 (.one 1) (.omitOne 0)
def masks := split2 (.one 2) (.one 2)

def row (u : Cut) : Window 2 := (some 0,u,())

theorem physical : DawnMix.Mixed demo masks := by
  rintro ⟨a,b,c,⟨⟩⟩
  revert a b c
  decide +kernel

theorem row_test (v u : Cut) :
    tripleTest demo (v,u,()) = decide (v=some 0) := by
  cases v <;> cases u <;> decide +revert +kernel

theorem row_exact (w : Window 2) : Triple demo w ↔ w.1=some 0 := by
  obtain ⟨v,u,⟨⟩⟩ := w
  exact (triple_iff demo (v,u,())).trans (by rw [row_test,decide_eq_true_iff])

theorem lost_row (u : Cut) : Lost [demo] (row u) := by
  have ht : carry demo (row u)%2≠0 ∧ bit (crop none demo) (row u)=0 ∧
      total (crop none demo) (mark (row u))=0 := by
    cases u <;> decide +revert +kernel
  refine ⟨⟨demo,List.mem_cons_self,ht.1⟩,?_⟩
  simp [descend,Active,ht.2.1,ht.2.2]

theorem unpaid (u : Cut) :
    ¬Seen [demo] masks (none,row u) ∧ bit demo (none,row u)=1 := by
  have ht : total demo (mark (none,row u))=0 ∧ total masks (mark (none,row u))=0 ∧
      bit demo (none,row u)=1 := by
    cases u <;> decide +revert +kernel
  exact ⟨by simp [Seen,ht.1,ht.2.1],ht.2.2⟩

end Ternary.Pratincole
