import Ternary.KiwiDegree

/-! A parity exchange excluding every one-box symmetric difference, including disjoint pairs. -/
namespace Ternary.Nightowl
open Lower Chart
set_option maxHeartbeats 4760000
set_option maxRecDepth 4766

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing

/-- The symmetric difference of no two occurrences is empty or one proper box. -/
def Solid (A : List (Box d)) := ∀ a b B, A.Perm (a::b::B) →
  ∀ N : List (Box d), (∀ p, (hit a p+hit b p)%2=tally N p) → 2≤N.length

/-- The multiplicity of the ordinary list can be supplied instead by at most k masks. -/
def Pay (A : List (Box d)) (k : Nat) := ∃ N : List (Box d),
  N.length≤k ∧ ∀ p, 2*tally N p=tally A p

theorem pay_perm (t : A.Perm B) (h : Pay A k) : Pay B k := by
  obtain ⟨N,q,f⟩ := h
  exact ⟨N,q,fun p => (f p).trans (total_perm t (fun a => hit a p))⟩

theorem exchange (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (n : 0<A.length) : ¬Pay A A.length := by
  rintro ⟨N,u,v⟩
  have r : DawnMix.Mixed C (M++N) := by
    intro p
    have t : tally (M++N) p=tally M p+tally N p := by simp [tally]
    have := h p
    have := s.mass p
    have := v p
    omega
  have := s.size
  have := z _ _ r (by rw [List.length_append];omega)
  omega

theorem solid (h : DawnMix.Mixed L M) (z : Reduced L M) : Solid L := by
  intro b c B r N f
  obtain ⟨X,u,v⟩ := row_cells b [c]
  have q : X.length≤1 := by
    rw [u,total_cons,adj]
    change (if live b c then 1 else 0)+0≤1
    split <;> decide
  have e : DawnMix.Mixed (N++B) (X++M) := by
    intro p
    have w : tally L p=hit b p+(hit c p+tally B p) :=
      total_perm r (fun a => hit a p)
    have i : tally X p=hit b p*(hit c p+0) := v p
    have y : tally (N++B) p=tally N p+tally B p := by simp [tally]
    have j : tally (X++M) p=tally X p+tally M p := by simp [tally]
    have l := h p
    have g := f p
    rcases CometCore.hitBit b p with a|a <;> rcases CometCore.hitBit c p with m|m <;>
      rw [a,m] at w i g <;> omega
  have p := r.length_eq
  rw [List.length_cons,List.length_cons] at p
  by_cases w : 2≤N.length
  · exact w
  have := z _ _ e (by rw [List.length_append,List.length_append];omega)
  rw [List.length_append] at this
  omega

end Ternary.Nightowl
