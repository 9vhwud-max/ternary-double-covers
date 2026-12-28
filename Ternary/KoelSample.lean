import Ternary.KoelPrices

/-! Reduce a boundary line to at most ten signatures. -/
namespace Ternary.Koel
open Lower Chart
set_option maxHeartbeats 2930000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
variable {x y z : Note} {c : Nat}

theorem full_under (h : ValidNote 0 x) (s : Boost x) : Under full x := by
  unfold Under full
  obtain ⟨a,_⟩ := h
  obtain ⟨b,f⟩ := s
  simp only;omega

theorem normalized (h : ValidNote c x) {u : Nat} (m : u≤c) (r : u≤3) :
    ∃ i : Fin 10, Under (sample u i.val) x ∧ (c%2=1 → i.val<6) := by
  obtain ⟨a,b,f⟩ := h
  have q : x.n=3 ∨ x.n=2 ∧ x.a=0 ∨ x.n=2 ∧ x.a=1 ∨
      x.n=1 ∧ x.a=0 ∨ x.n=1 ∧ x.a=1 ∨ x.n=1 ∧ x.a=2 ∨
      x.n=0 ∧ x.a=0 ∨ x.n=0 ∧ x.a=1 ∨ x.n=0 ∧ x.a=2 ∨ x.n=0 ∧ x.a=3 := by omega
  rcases q with z|z|z|z|z|z|z|z|z|z
  · refine ⟨0,?_⟩
    change Under (sample u 0) x ∧ (c%2=1 → 0<6)
    simp only [Under,sample]
    omega
  · refine ⟨1,?_⟩
    change Under (sample u 1) x ∧ (c%2=1 → 1<6)
    simp only [Under,sample]
    omega
  · refine ⟨2,?_⟩
    change Under (sample u 2) x ∧ (c%2=1 → 2<6)
    simp only [Under,sample]
    omega
  · refine ⟨3,?_⟩
    change Under (sample u 3) x ∧ (c%2=1 → 3<6)
    simp only [Under,sample]
    omega
  · refine ⟨4,?_⟩
    change Under (sample u 4) x ∧ (c%2=1 → 4<6)
    simp only [Under,sample]
    omega
  · refine ⟨5,?_⟩
    change Under (sample u 5) x ∧ (c%2=1 → 5<6)
    simp only [Under,sample]
    omega
  · refine ⟨6,?_⟩
    change Under (sample u 6) x ∧ (c%2=1 → 6<6)
    simp only [Under,sample]
    omega
  · refine ⟨7,?_⟩
    change Under (sample u 7) x ∧ (c%2=1 → 7<6)
    simp only [Under,sample]
    omega
  · refine ⟨8,?_⟩
    change Under (sample u 8) x ∧ (c%2=1 → 8<6)
    simp only [Under,sample]
    omega
  · refine ⟨9,?_⟩
    change Under (sample u 9) x ∧ (c%2=1 → 9<6)
    simp only [Under,sample]
    omega

theorem compact (h : ValidNote c x) (m : c%2=1) {u : Nat} (b : u≤c) (r : u≤3) :
    ∃ i : Fin 6, Under (sample u i.val) x := by
  obtain ⟨i,g,t⟩ := normalized h b r
  exact ⟨⟨i.val,t m⟩,g⟩

end Ternary.Koel
