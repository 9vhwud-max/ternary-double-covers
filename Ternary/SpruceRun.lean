import Ternary.SpruceGlue

/-! Internal kernel checks on pairs of short rows, grouped by the total excess. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


set_option maxHeartbeats 40000000
set_option maxRecDepth 12000
theorem p01_run : coverPairs sides p01ok p01=true := by decide +kernel
theorem p02_run : coverPairs sides p02ok p02=true := by decide +kernel
theorem p03_run : coverPairs sides p03ok p03=true := by decide +kernel
theorem p04_run : coverPairs centrals p04ok p04=true := by decide +kernel
theorem p12_run : coverPairs sides p12ok p12=true := by decide +kernel
theorem p13_run : coverPairs sides p13ok p13=true := by decide +kernel
theorem p14_run : coverPairs centrals p14ok p14=true := by decide +kernel
theorem p23_run : coverPairs sides p23ok p23=true := by decide +kernel
theorem p24_run : coverPairs centrals p24ok p24=true := by decide +kernel
theorem p34_run : coverPairs centrals p34ok p34=true := by decide +kernel

private theorem lights (x : Ten) (h : mass x=14) (p : passes x=true) :
    (row0 x ∈ sides ∧ row1 x ∈ sides) ∨
    (row0 x ∈ sides ∧ row2 x ∈ sides) ∨
    (row0 x ∈ sides ∧ row3 x ∈ sides) ∨
    (row0 x ∈ sides ∧ row4 x ∈ centrals) ∨
    (row1 x ∈ sides ∧ row2 x ∈ sides) ∨
    (row1 x ∈ sides ∧ row3 x ∈ sides) ∨
    (row1 x ∈ sides ∧ row4 x ∈ centrals) ∨
    (row2 x ∈ sides ∧ row3 x ∈ sides) ∨
    (row2 x ∈ sides ∧ row4 x ∈ centrals) ∨
    (row3 x ∈ sides ∧ row4 x ∈ centrals) := by
  have eq : wt (row0 x)+wt (row1 x)+wt (row2 x)+wt (row3 x)+wt (row4 x)=42 := by
    simp only [mass,wt,row0,row1,row2,row3,row4] at h ⊢
    omega
  simp only [passes,Bool.and_eq_true,valid_iff] at p
  grind

theorem no_ten (x : Ten) (h : mass x=14) (p : passes x=true) : fails x=true := by
  have u : acceptable x=true := by
    rcases lights x h p with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact coverPairs_use p01_run u v (p01_rec x h)
    · exact coverPairs_use p02_run u v (p02_rec x h)
    · exact coverPairs_use p03_run u v (p03_rec x h)
    · exact coverPairs_use p04_run u v (p04_rec x h)
    · exact coverPairs_use p12_run u v (p12_rec x h)
    · exact coverPairs_use p13_run u v (p13_rec x h)
    · exact coverPairs_use p14_run u v (p14_rec x h)
    · exact coverPairs_use p23_run u v (p23_rec x h)
    · exact coverPairs_use p24_run u v (p24_rec x h)
    · exact coverPairs_use p34_run u v (p34_rec x h)
  simpa [acceptable,h,p] using u

/-- Strict improvement of Joint.five_gap, independent of the total size. -/
theorem sixteen {L : List (Box 5)} (h : Double L) (a : C L 0=0)
    (b : C L 1=3) (c : C L 2=8) : 16 ≤ C L 3 := by
  have := five_gap h a b c
  have := Xylem.vol5 h
  apply Nat.le_of_not_gt
  intro low
  have eq : C L 3=14 := by omega
  obtain ⟨s,i,j,k,l,n⟩ := setup h a b c
  have no := no_ten _ ((ten_sum L n.frame).trans eq) n.test.1
  rw [n.test.2] at no
  contradiction

end Ternary.Spruce
