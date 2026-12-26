import Ternary.GannetWheel

/-! All the exceptional faces in the family are parallel. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


def Fixed (B : List (Box d)) (r : Point d) :=
  ∀ b∈B, ∀ c∈B, Root.agreement r b≠0 → Root.agreement r c≠0 →
    ∀ i, Free r b i → Free r c i

theorem fixed_coherent {B : List (Box d)} (h : Fixed B r) :
    Coherent (tag [] B) r := by
  intro m a ha u hu he hf _ _
  simp only [tag,List.map_nil,List.nil_append,List.mem_map] at ha hu
  obtain ⟨b,hb,rfl⟩ := ha
  obtain ⟨c,hc,rfl⟩ := hu
  exact h b hb c hc he hf

theorem wheels_cons {n : Nat} {b : Box (n+2+1)}
    (h : b∈wheels (n+1)) : b.1≠.one 0 ∧ b.2∈wheels n := by
  simp only [wheels,layer,List.mem_append,List.mem_map] at h
  rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> exact ⟨by simp [prefixSide],hv⟩

theorem wheel_unique (b : Box 2) (hb : b∈wheel) (he : Root.agreement (origin 0) b ≠ 0) :
    b = (.one 0,.one 0,()) := by
  simp only [wheel,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact False.elim (he rfl)

theorem wheels_fixed (n : Nat) : Fixed (wheels n) (origin n) := by
  induction n with
  | zero =>
    intro b hb c hc he hf
    rw [wheel_unique b hb he,wheel_unique c hc hf]
    exact fun _ h => h
  | succ n ih =>
    intro b hb c hc he hf i hi
    obtain ⟨eb,vb⟩ := wheels_cons hb
    obtain ⟨ec,vc⟩ := wheels_cons hc
    have agree (x : Box (n+2+1)) (ex : x.1≠.one 0) :
        Root.agreement (origin (n+1)) x = Root.agreement (origin n) x.2 := by
      change (if x.1=.one 0 then Root.agreement (origin n) x.2+1
        else Root.agreement (origin n) x.2) = _
      rw [ite_eq_right ex]
    rw [agree b eb] at he
    rw [agree c ec] at hf
    cases i using Fin.cases with
    | zero => exact False.elim (eb hi)
    | succ i => exact ih b.2 vb c.2 vc he hf i hi

end Ternary.Gannet
