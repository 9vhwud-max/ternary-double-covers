import Ternary.KiteEight

/-! An occurrence-level Mantel argument.  Overlapping triples cannot
hide on an axis with fewer than three two-point sides. -/
namespace Ternary.Lime
open Lower Chart DawnMix CometCore CometInd Beacon HaloAxis
open scoped Classical
set_option maxHeartbeats 2400000
variable {d : Nat} {A : List (Box d)}

theorem permSum {α : Type} {B C : List α} (p : B.Perm C) (f : α → Nat) :
    total B f = total C f := by
  induction p with
  | nil => rfl
  | cons => simp only [total_cons];omega
  | swap => simp only [total_cons];omega
  | trans _ _ u v => exact u.trans v

private theorem edgePerm {B : List (Box d)} (p : A.Perm B) :
    CometInd.edges A = CometInd.edges B := by
  have e := Kite.missing A
  have f := Kite.missing B
  rw [p.length_eq,permSum p,show (fun b => total A (Kite.miss b)) =
    (fun b => total B (Kite.miss b)) from funext fun b => permSum p _] at e
  omega

theorem extract {α : Type} {L : List α} {a : α} (m : a ∈ L) :
    ∃ B, L.Perm (a::B) := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.refl _⟩
    obtain ⟨C,p⟩ := ih m
    exact ⟨b::C,(p.cons b).trans (.swap _ _ _)⟩

def Triangle (L : List (Box d)) : Prop :=
  ∃ b c e R, L.Perm (b::c::e::R) ∧ live b c ∧ live b e ∧ live c e

private theorem inheritTail {B R : List (Box d)} (p : A.Perm (B++R)) (no : ¬Triangle A) :
    ¬ Triangle R := by
  rintro ⟨u,v,w,S,g,x,y,t⟩
  have e : (B++R).Perm (R++B) := List.perm_append_comm
  exact no ⟨u,v,w,S++B,p.trans (e.trans (g.append_right B)),x,y,t⟩

/-- Removing two adjacent occurrences leaves at most one incidence
per other occurrence if their neighbourhoods do not meet. -/
theorem mantel (no : ¬ Triangle A) : 4*CometInd.edges A ≤ A.length*A.length := by
  induction A using (measure List.length).wf.induction with
  | h A ih =>
    cases A with
    | nil => exact Nat.le_refl 0
    | cons b L =>
      by_cases h : ∃ c ∈ L, live b c
      · obtain ⟨c,m,bc⟩ := h
        obtain ⟨R,p⟩ := extract m
        have q := p.cons b
        have lt : R.length < (b::L).length := by rw [q.length_eq];simp;omega
        have z := ih R lt (inheritTail (B:=[b,c]) q no)
        have w : total R (adj b)+total R (adj c) ≤ total R (fun _ => 1) := by
          rw [←total_plus]
          apply total_le;intro e n
          obtain ⟨S,r⟩ := extract n
          unfold adj;split <;> split <;> try decide
          next be ce => exact False.elim (no ⟨b,c,e,S,q.trans ((r.cons c).cons b),bc,be,ce⟩)
        rw [total_const,Nat.one_mul] at w
        rw [edgePerm q,q.length_eq]
        have v : adj b c = 1 := ite_eq_left bc
        unfold CometInd.edges at *
        simp only [duos,total_cons,List.length_cons,v]
        grind
      have z := ih L (show L.length < (b::L).length by simp)
        (inheritTail (B:=[b]) (.refl _) no)
      have e := total_le L (adj b) (fun _ => 0) (fun c m => by
        rw [adj,ite_eq_right (show ¬live b c from fun a => h ⟨c,m,a⟩)];exact Nat.le_refl _)
      rw [total_const] at e
      unfold CometInd.edges at *
      simp only [duos,List.length_cons]
      grind

end Ternary.Lime
