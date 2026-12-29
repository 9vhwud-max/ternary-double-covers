import Ternary.StoneturnerSizes

/-! First-letter recursion of the three coupled tests. -/
namespace Ternary.Stoneturner
open Lower Chart
set_option maxHeartbeats 3860000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Scaup
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem line (s t : Side) (u : Cut) (b c : Box d) (x : Window d) :
    endMark (d:=d+1) (u,x) (s,b) (t,c)=first s t u*endMark x b c ∧
    DawnCut.bright (d:=d+1) (u,x) (s,b) (t,c)=both s t u*DawnCut.bright x b c ∧
    matched (d:=d+1) (u,x) (s,b) (t,c)=
      both s t u*matched x b c+big s t u*DawnCut.bright x b c := by
  have v : trace x b c≤vol x b := by rw [split_mass x b c];omega
  have w : trace x b c≤vol x c := by rw [split_mass x c b,CometInd.swap x c b];omega
  rw [end_one (d:=d+1) (u,x) (s,b) (t,c),bright_one (d:=d+1) (u,x) (s,b) (t,c)]
  simp only [end_one,bright_one,matched,vol,Forktail.row,first,both,big]
  rcases choices s t u with a|⟨a,k,m⟩|⟨a,k⟩|⟨a,k,m⟩|⟨a,k,m⟩
  · simp [a]
  · simp [a,k,m]
  · have j : ¬(2*vol x b=2 ∧ overlap u t*vol x c=2 ∧ trace x b c=2) := by omega
    simp [a,k,j] <;> grind
  · have j : ¬(vol x b=2 ∧ 2*vol x c=2 ∧ trace x b c=2) := by omega
    simp [a,k,m,j] <;> grind
  simp [a,k,m] <;> grind

end Ternary.Stoneturner
