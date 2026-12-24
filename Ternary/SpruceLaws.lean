import Ternary.SpruceBand

/-! All three transverse pair rows, including the constraints at one unit above minimum. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {p t a b c : Six}

def centrals := center ++ cplus
def sides := regular ++ nplus

def valid (n : Nat) (xs : List Six) (v : Six) :=
  decide (n ≤ wt v) && (decide (n+2 ≤ wt v) || seen v xs)

theorem valid_iff {n : Nat} {xs : List Six} {v : Six} :
    valid n xs v = true ↔ n ≤ wt v ∧ (n+2 ≤ wt v ∨ v ∈ xs) := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,seen_iff]

theorem boundC (h : Mix ps t a b c)
    (A : Floor a 8 center) (B : Floor b 8 center) (C : Floor c 8 center) :
    valid 8 centrals t = true ∧ (toHub t = true → a.r=0 ∨ b.r=0 ∨ c.r=0) := by
  have w := h.total
  rw [show wt ps = 8 by rfl] at w
  unfold Floor at A B C
  rw [valid_iff]
  have lo : 8 ≤ wt t := by omega
  by_cases hi : 10 ≤ wt t
  · refine ⟨⟨lo,.inl hi⟩,?_⟩
    simp only [toHub,hits_iff]
    intro e; rw [e] at hi; exfalso; exact (by decide : ¬10 ≤ wt (⟨0,0,4,4,0,0⟩ : Six)) hi
  have e : CRule t a b c = true := by
    rcases A with ha|⟨ha,ia⟩ <;> rcases B with hb|⟨hb,ib⟩ <;>
        rcases C with hc|⟨hc,ic⟩ <;> try omega
    · have u := interval_use bandC h.turn (by omega) ib ic
      simp [goodC] at u
      simp [CRule,u.1,u.2]
    · have u := interval_use bandC h.swap (by omega) ia ic
      simp [goodC] at u
      simp [CRule,u.1,u.2]
    · have u := interval_use bandC h (by omega) ia ib
      simp [goodC] at u
      simp [CRule,u.1,u.2]
    · exact base_use baseC h ia ib ic
  simp only [CRule,Bool.and_eq_true,Bool.or_eq_true,seen_iff,beq_iff_eq] at e
  refine ⟨⟨lo,.inr (List.mem_append.mpr e.1)⟩,?_⟩
  intro t0
  simpa [t0,or_assoc] using e.2

private theorem highB (h : Mix pn t a b c) (u : goodB t b c = true) :
    NRule t a b c = true := by
  have e : a.t+b.t+c.t=pn.t+2*t.t := h.2.2.2.2.1.1
  simp only [goodB,NRule,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at u ⊢
  refine ⟨⟨.inr u.1.1,.inl u.1.2⟩,?_⟩
  rcases u.2 with w|w
  · exact .inl w
  exact .inr (by omega)

private theorem highA {x : Six} (u : goodA t a x = true) : NRule t a b c = true := by
  simp only [goodA,NRule,Bool.and_eq_true,Bool.or_eq_true] at u ⊢
  exact ⟨⟨.inr u.1.1,.inl u.1.2⟩,u.2⟩

theorem boundN (h : Mix pn t a b c)
    (A : Floor a 4 fixedSide) (B : Floor b 7 regular) (C : Floor c 7 regular) :
    valid 7 sides t = true ∧ ((fromSide t || fromHub t) = true → t=b) ∧
    (toSide t = true → a.t=0) := by
  have w := h.total
  rw [show wt pn=4 by rfl] at w
  unfold Floor at A B C
  rw [valid_iff]
  have lo : 7 ≤ wt t := by omega
  by_cases hi : 9 ≤ wt t
  · refine ⟨⟨lo,.inl hi⟩,?_,?_⟩ <;> simp only [toSide,fromSide,fromHub,Bool.or_eq_true,hits_iff]
    · rintro ((e|e)|e) <;> rw [e] at hi <;> exfalso <;> revert hi <;> decide
    · rintro ((e|e)|e) <;> rw [e] at hi <;> exfalso <;> revert hi <;> decide
  have e : NRule t a b c = true := by
    rcases A with ha|⟨ha,ia⟩ <;> rcases B with hb|⟨hb,ib⟩ <;>
        rcases C with hc|⟨hc,ic⟩ <;> try omega
    · exact highB h (interval_use bandB h.turn (by omega) ib ic)
    · have u := interval_use bandA h.swap (by omega) ia ic
      exact highA u
    · exact highA (interval_use bandA h (by omega) ia ib)
    · exact base_use baseN h ia ib ic
  simp only [NRule,Bool.and_eq_true] at e
  refine ⟨⟨lo,.inr (List.mem_append.mpr (by simpa [seen_iff] using e.1.1))⟩,?_,?_⟩
  · intro t0
    have eq := e.1.2
    rw [t0] at eq
    simp [hits_iff] at eq
    exact eq.1
  · intro t0; simpa [t0] using e.2

end Ternary.Spruce
