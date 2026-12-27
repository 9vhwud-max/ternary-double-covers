import Ternary.FlycatcherMerge

/-! A verified test on a pair of templates. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem agree_self (e : Sheet j) (p q : Bool) : Agree p e q e := by
  induction j generalizing p q with
  | zero => trivial
  | succ j ih => exact ⟨fun _ _ _ _ => rfl,ih _ _ _⟩

theorem agree_flip {e f : Sheet j} {p q : Bool} (h : Agree p e q f) :
    Agree q f p e := by
  induction j generalizing p q with
  | zero => trivial
  | succ j ih => exact ⟨fun hq hp hf he => (h.1 hp hq he hf).symm,ih h.2⟩

theorem agree_early {e f : Sheet j} {p q : Bool} (h : Agree true e true f) :
    Agree p e q f := by
  induction j generalizing p q with
  | zero => trivial
  | succ j ih =>
    refine ⟨fun _ _ => h.1 rfl rfl,ih ?_⟩
    simpa [encountered] using h.2

theorem two_templates {e f : Sheet j} (h : DawnMix.Mixed A.flatten M)
    (he : Solid A) (hx : Agree false e false f)
    (hg : ∀ C∈A, (∀ b∈C, Matches e b) ∨ (∀ b∈C, Matches f b)) :
    2^j+groups A ≤ A.flatten.length+M.length := by
  apply templates (X:=fun t => t=e ∨ t=f) h he
  · rintro _ (rfl|rfl) _ (rfl|rfl)
    · exact agree_self _ _ _
    · exact hx
    · exact agree_flip hx
    · exact agree_self _ _ _
  intro C hc
  rcases hg C hc with hm|hm
  · exact ⟨e,.inl rfl,hm⟩
  exact ⟨f,.inr rfl,hm⟩

def same : {j : Nat} → Sheet j → Sheet j → Bool
  | 0, _, _ => true
  | _+1, e, f => decide (e.1=f.1) && same e.2 f.2

theorem same_iff (e f : Sheet j) : same e f=true ↔ e=f := by
  induction j with
  | zero => cases e; cases f; simp [same]; rfl
  | succ j ih =>
    obtain ⟨a,e⟩ := e
    obtain ⟨b,f⟩ := f
    simp [same,ih]
    exact ⟨fun h => Prod.ext h.1 h.2,fun h => by cases h; exact ⟨rfl,rfl⟩⟩

/-- The template test uses only the positions and the labels of fixed sides. -/
def test : {j : Nat} → Bool → Sheet j → Bool → Sheet j → Bool
  | 0, _, _, _, _ => true
  | _+1, p, e, q, f =>
    (if p=true ∧ q=true ∧ e.1=none ∧ f.1=none then same e.2 f.2 else true) &&
    test (encountered p e.1) e.2 (encountered q f.1) f.2

theorem test_iff (p : Bool) (e : Sheet j) (q : Bool) (f : Sheet j) :
    test p e q f=true ↔ Agree p e q f := by
  induction j generalizing p q with
  | zero => simp [test,Agree]
  | succ j ih =>
    rw [test,Bool.and_eq_true,Agree,ih]
    split <;> simp only [same_iff] <;> grind

end Ternary.Flycatcher
