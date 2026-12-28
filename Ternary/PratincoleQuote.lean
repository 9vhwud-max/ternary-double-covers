import Ternary.PratincoleColour

/-! Count obstruction and one-group criterion, with no bound on the dimension. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def Quote (A : List (List (Box j))) (i : Fin j) :=
  (∃ C∈A, ∀ v, 3≤Hoopoe.pop C i v) ∨
  ∃ C∈A, ∃ D∈A, C≠D ∧ (∀ v, 2≤Hoopoe.pop C i v) ∧ (∀ v, 2≤Hoopoe.pop D i v)

theorem quote (h : DawnMix.Mixed A.flatten M) (he : Solid A)
    (ha : A.flatten.length+M.length<2^j+groups A) : ∃ i, Quote A i := by
  obtain ⟨i,hi⟩ := obstruction h he ha
  refine ⟨i,?_⟩
  rcases hi with ⟨C,hc,ht⟩|⟨C,hc,D,hd,hne,ht,hg⟩
  · exact .inl ⟨C,hc,fun _ => Nat.le_trans ht (capacity _ _ _)⟩
  exact .inr ⟨C,hc,D,hd,hne,fun _ => Nat.le_trans ht (capacity _ _ _),
    fun _ => Nat.le_trans hg (capacity _ _ _)⟩

theorem single_group (h : DawnMix.Mixed L M) (hf : ∀ i, rate L i≤2) :
    2^j+Greylag.live L ≤ L.length+M.length := by
  have hs : Solid [L] := by simpa [Solid,Even] using even (mixed_even h)
  have ha : Share [L] := by
    apply allocate
    intro i
    have := hf i
    simp [Jam];omega
  have hm : DawnMix.Mixed [L].flatten M := by simpa using h
  simpa [groups] using broadcast hm hs ha

theorem low_fee (h : DawnMix.Mixed L M) (hf : ∀ i, ∃ v, Hoopoe.pop L i v≤2) :
    2^j+Greylag.live L ≤ L.length+M.length := by
  apply single_group h
  intro i
  obtain ⟨v,hv⟩ := hf i
  exact Nat.le_trans (capacity L i v) hv

end Ternary.Pratincole
