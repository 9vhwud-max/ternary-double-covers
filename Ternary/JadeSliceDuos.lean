import Ternary.JadeSliceRules

/-! An automatic simultaneous savings certificate: on a mixed slice
each repeated ordinary projection occurs exactly twice. -/
namespace Ternary.JadeSlice
open Lower Chart DawnMix
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {A M B N C L : List (Box d)} {r s : Nat}

noncomputable def repeats : List (Box d) → Nat
  | [] => 0
  | b::L => repeats L + if b ∈ L then 1 else 0

private theorem fullHit (b : Box d) : ∃ t, hit b t = 1 := by
  induction d with
  | zero => exact ⟨(),rfl⟩
  | succ d ih =>
    have slot (s : Side) : ∃ i, s.hit i = 1 := by
      cases s with
      | one x | omitOne x => revert x;decide
    obtain ⟨i,y⟩ := slot b.1
    obtain ⟨x,e⟩ := ih b.2
    exact ⟨(i,x),by simp [hit,e,y]⟩

private theorem entry (b : Box d) (A : List (Box d)) (t : Point d) :
    tally (b::A) t = hit b t + tally A t := by simp [tally]

private theorem inside {b : Box d} {t : Point d} (m : b ∈ A) (e : hit b t=1) :
    1 ≤ tally A t := by
  induction A with
  | nil => contradiction
  | cons x A ih =>
    rw [entry]
    rcases List.mem_cons.mp m with rfl|w
    · omega
    have := ih w;omega

private theorem combine (b : Box d) (m : b ∈ B) (a : Replace A [] B N r) :
    ∃ C : List (Box d), B.Perm (b::C) ∧ Replace (b::A) [] C (b::N) (r+1) := by
  obtain ⟨L,K,e⟩ := List.mem_iff_append.mp m
  have p : B.Perm (b::(L++K)) := by
    rw [e]
    exact List.perm_middle
  refine ⟨_,p,?_⟩
  have j : Replace (b::A) [] (b::B) N r :=
    by simpa using (unchanged [b] []).join a
  have z := j.comp (reorder (p.cons b) (List.Perm.refl N))
  exact z.comp ((collapse b).join (unchanged (L++K) N))

theorem pack (A : List (Box d)) (h : ∀ t, tally A t ≤ 2) :
    ∃ B N, Replace A [] B N (repeats A) ∧
      ∀ b ∈ A, ∀ t, hit b t=1 → tally A t=1 → b ∈ B := by
  induction A with
  | nil => exact ⟨[],[],unchanged _ _,by simp⟩
  | cons b A ih =>
    simp only [entry] at h
    obtain ⟨B,N,a,single⟩ := ih (fun t => by have := h t;omega)
    rw [repeats]
    by_cases m : b ∈ A
    · obtain ⟨t,p⟩ := fullHit b
      have k := h t
      have u := inside m p
      have w := single b m t p (by omega)
      obtain ⟨C,e,r⟩ := combine b w a
      rw [ite_eq_left m]
      refine ⟨C,b::N,r,?_⟩
      intro c hc y hy ty
      rw [entry] at ty
      have n : c ≠ b := by
        intro eq
        subst c
        have := inside m hy; omega
      have nc := (List.mem_cons.mp hc).resolve_left n
      have := inside nc hy
      have v := e.mem_iff.mp (single c nc y hy (by omega))
      exact (List.mem_cons.mp v).resolve_left n
    rw [ite_eq_right m,Nat.add_zero]
    have j : Replace (b::A) [] (b::B) N (repeats A) :=
      by simpa using (unchanged [b] []).join a
    refine ⟨b::B,N,j,?_⟩
    intro c hc y hy ty
    rw [entry] at ty
    rcases List.mem_cons.mp hc with rfl|nc
    · exact List.mem_cons_self
    have := inside nc hy
    exact List.mem_cons_of_mem _ (single c nc y hy (by omega))

theorem duplicates (h : Mixed A M) : Saves A M (repeats A) := by
  obtain ⟨B,N,a,_⟩ := pack A (fun t => by have := h t;omega)
  exact ⟨B,N++M, by simpa using a.join (unchanged [] M)⟩

theorem duplicateFee {k : Nat} {B N : List (Box k)} (h : Mixed A M)
    (f : Face A M k B N) (lo : Floor k) : 2^k+repeats B ≤ B.length+N.length := by
  have s : Mixed B N := by
    clear lo
    induction f with
    | start => exact h
    | fix _ i v ih => exact HaloAxis.sliceMixed ih i v
  exact (duplicates s).fee s lo

end Ternary.JadeSlice
