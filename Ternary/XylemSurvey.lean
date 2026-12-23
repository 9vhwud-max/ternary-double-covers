import Ternary.XylemLoop

/-! The 64 possible rank profiles in the size-22 sieve. No native
evaluation or external solver is used to establish the finite checks. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000

private theorem band0_3 {c t z : Nat} (h : validRank 0 3 c t z) :
    survey 0 3 c t z = true := by
  unfold validRank at h
  have opt : (c=7 ∧ t=8 ∧ z=4) ∨
      (c=9 ∧ t=5 ∧ z=5) ∨
      (c=11 ∧ t=2 ∧ z=6) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band0_5 {c t z : Nat} (h : validRank 0 5 c t z) :
    survey 0 5 c t z = true := by
  unfold validRank at h
  have opt : (c=2 ∧ t=12 ∧ z=3) ∨
      (c=4 ∧ t=9 ∧ z=4) ∨
      (c=6 ∧ t=6 ∧ z=5) ∨
      (c=8 ∧ t=3 ∧ z=6) ∨
      (c=10 ∧ t=0 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band0_7 {c t z : Nat} (h : validRank 0 7 c t z) :
    survey 0 7 c t z = true := by
  unfold validRank at h
  have opt : (c=1 ∧ t=10 ∧ z=4) ∨
      (c=3 ∧ t=7 ∧ z=5) ∨
      (c=5 ∧ t=4 ∧ z=6) ∨
      (c=7 ∧ t=1 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band0_9 {c t z : Nat} (h : validRank 0 9 c t z) :
    survey 0 9 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=8 ∧ z=5) ∨
      (c=2 ∧ t=5 ∧ z=6) ∨
      (c=4 ∧ t=2 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band0_11 {c t z : Nat} (h : validRank 0 11 c t z) :
    survey 0 11 c t z = true := by
  unfold validRank at h
  have opt : (c=1 ∧ t=3 ∧ z=7) ∨
      (c=3 ∧ t=0 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band0_13 {c t z : Nat} (h : validRank 0 13 c t z) :
    survey 0 13 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=1 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩
  decide +kernel

private theorem band2_0 {c t z : Nat} (h : validRank 2 0 c t z) :
    survey 2 0 c t z = true := by
  unfold validRank at h
  have opt : (c=8 ∧ t=8 ∧ z=4) ∨
      (c=10 ∧ t=5 ∧ z=5) ∨
      (c=12 ∧ t=2 ∧ z=6) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band2_2 {c t z : Nat} (h : validRank 2 2 c t z) :
    survey 2 2 c t z = true := by
  unfold validRank at h
  have opt : (c=5 ∧ t=9 ∧ z=4) ∨
      (c=7 ∧ t=6 ∧ z=5) ∨
      (c=9 ∧ t=3 ∧ z=6) ∨
      (c=11 ∧ t=0 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band2_4 {c t z : Nat} (h : validRank 2 4 c t z) :
    survey 2 4 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=13 ∧ z=3) ∨
      (c=2 ∧ t=10 ∧ z=4) ∨
      (c=4 ∧ t=7 ∧ z=5) ∨
      (c=6 ∧ t=4 ∧ z=6) ∨
      (c=8 ∧ t=1 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band2_6 {c t z : Nat} (h : validRank 2 6 c t z) :
    survey 2 6 c t z = true := by
  unfold validRank at h
  have opt : (c=1 ∧ t=8 ∧ z=5) ∨
      (c=3 ∧ t=5 ∧ z=6) ∨
      (c=5 ∧ t=2 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band2_8 {c t z : Nat} (h : validRank 2 8 c t z) :
    survey 2 8 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=6 ∧ z=6) ∨
      (c=2 ∧ t=3 ∧ z=7) ∨
      (c=4 ∧ t=0 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band2_10 {c t z : Nat} (h : validRank 2 10 c t z) :
    survey 2 10 c t z = true := by
  unfold validRank at h
  have opt : (c=1 ∧ t=1 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩
  decide +kernel

private theorem band4_1 {c t z : Nat} (h : validRank 4 1 c t z) :
    survey 4 1 c t z = true := by
  unfold validRank at h
  have opt : (c=3 ∧ t=10 ∧ z=4) ∨
      (c=5 ∧ t=7 ∧ z=5) ∨
      (c=7 ∧ t=4 ∧ z=6) ∨
      (c=9 ∧ t=1 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band4_3 {c t z : Nat} (h : validRank 4 3 c t z) :
    survey 4 3 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=11 ∧ z=4) ∨
      (c=2 ∧ t=8 ∧ z=5) ∨
      (c=4 ∧ t=5 ∧ z=6) ∨
      (c=6 ∧ t=2 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band4_5 {c t z : Nat} (h : validRank 4 5 c t z) :
    survey 4 5 c t z = true := by
  unfold validRank at h
  have opt : (c=1 ∧ t=6 ∧ z=6) ∨
      (c=3 ∧ t=3 ∧ z=7) ∨
      (c=5 ∧ t=0 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band4_7 {c t z : Nat} (h : validRank 4 7 c t z) :
    survey 4 7 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=4 ∧ z=7) ∨
      (c=2 ∧ t=1 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band6_0 {c t z : Nat} (h : validRank 6 0 c t z) :
    survey 6 0 c t z = true := by
  unfold validRank at h
  have opt : (c=1 ∧ t=11 ∧ z=4) ∨
      (c=3 ∧ t=8 ∧ z=5) ∨
      (c=5 ∧ t=5 ∧ z=6) ∨
      (c=7 ∧ t=2 ∧ z=7) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band6_2 {c t z : Nat} (h : validRank 6 2 c t z) :
    survey 6 2 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=9 ∧ z=5) ∨
      (c=2 ∧ t=6 ∧ z=6) ∨
      (c=4 ∧ t=3 ∧ z=7) ∨
      (c=6 ∧ t=0 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band6_4 {c t z : Nat} (h : validRank 6 4 c t z) :
    survey 6 4 c t z = true := by
  unfold validRank at h
  have opt : (c=1 ∧ t=4 ∧ z=7) ∨
      (c=3 ∧ t=1 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

private theorem band6_6 {c t z : Nat} (h : validRank 6 6 c t z) :
    survey 6 6 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=2 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩
  decide +kernel

private theorem band8_1 {c t z : Nat} (h : validRank 8 1 c t z) :
    survey 8 1 c t z = true := by
  unfold validRank at h
  have opt : (c=0 ∧ t=7 ∧ z=6) ∨
      (c=2 ∧ t=4 ∧ z=7) ∨
      (c=4 ∧ t=1 ∧ z=8) := by omega
  rcases opt with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    decide +kernel

theorem exhaustive {a b c t z : Nat} (h : validRank a b c t z) :
    survey a b c t z = true := by
  have g := h
  unfold validRank at g
  have u : a=0 ∨ a=2 ∨ a=4 ∨ a=6 ∨ a=8 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl
  · have v : b=3 ∨ b=5 ∨ b=7 ∨ b=9 ∨ b=11 ∨ b=13 := by omega
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl
    · exact band0_3 h
    · exact band0_5 h
    · exact band0_7 h
    · exact band0_9 h
    · exact band0_11 h
    · exact band0_13 h
  · have v : b=0 ∨ b=2 ∨ b=4 ∨ b=6 ∨ b=8 ∨ b=10 := by omega
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl
    · exact band2_0 h
    · exact band2_2 h
    · exact band2_4 h
    · exact band2_6 h
    · exact band2_8 h
    · exact band2_10 h
  · have v : b=1 ∨ b=3 ∨ b=5 ∨ b=7 := by omega
    rcases v with rfl|rfl|rfl|rfl
    · exact band4_1 h
    · exact band4_3 h
    · exact band4_5 h
    · exact band4_7 h
  · have v : b=0 ∨ b=2 ∨ b=4 ∨ b=6 := by omega
    rcases v with rfl|rfl|rfl|rfl
    · exact band6_0 h
    · exact band6_2 h
    · exact band6_4 h
    · exact band6_6 h
  · have v : b=1 := by omega
    rcases v with rfl
    exact band8_1 h

theorem canonical_short {L : List (Box 4)} (h : Admits L) (o : ordered (table L) = true) :
    table L ∈ shortlist :=
  survey_use (exhaustive (rank_ok h.1 h.2)) o (scored_ok h.1) (pay h.1 h.2)
    (units_ok h.1) (scan_ok h.1)

end Ternary.Xylem
