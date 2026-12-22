import Ternary.DawnFindBase

namespace Ternary.DawnFind
open Lower CometCore
set_option maxHeartbeats 3000000

def choices {α : Type} : List α → List (List α)
  | [] => [[]]
  | b :: L => choices L ++ (choices L).map (b :: ·)

theorem select {α : Type} {T A B : List α} (p : T.Perm (A ++ B)) :
    ∃ Z ∈ choices T, Z.Perm A := by
  induction T generalizing A B with
  | nil =>
    have := p.length_eq
    rw [List.length_append,List.length_nil] at this
    rw [List.length_eq_zero_iff.mp (show A.length = 0 by omega)]
    exact ⟨[],List.mem_cons_self ..,List.Perm.refl _⟩
  | cons b L ih =>
    have u := p.mem_iff.mp (List.mem_cons_self ..)
    rw [choices]
    rcases List.mem_append.mp u with h|h
    · obtain ⟨R,S,rfl⟩ := List.mem_iff_append.mp h
      have w := List.perm_middle (l₁:=R) (l₂:=S) (a:=b)
      obtain ⟨Z,z,q⟩ := ih (p.trans (w.append_right B)).cons_inv
      exact ⟨b::Z,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨Z,z,rfl⟩)),(q.cons b).trans w.symm⟩
    · obtain ⟨R,S,rfl⟩ := List.mem_iff_append.mp h
      have w := List.perm_middle (l₁:=R) (l₂:=S) (a:=b)
      obtain ⟨Z,z,q⟩ := ih ((p.trans (w.append_left A)).trans List.perm_middle).cons_inv
      exact ⟨Z,List.mem_append.mpr (Or.inl z),q⟩

def whole : Window 3 := (none,none,none,())

def singles (A : List (Box 3)) := mass whole (fun t => tally A t % 2)

def ok (A : List (Box 3)) := decide
  (0 < A.length → A.length < 5 →
    0 < singles A ∧ (1 < A.length → 8 < singles A ∧ 8*A.length < bill A + 16))

theorem table : (choices C).all ok = true := by decide +kernel

theorem valid {A B : List (Box 3)} (p : C.Perm (A ++ B))
    (a : 0 < A.length) (b : 0 < B.length) :
    0 < singles A ∧ (1 < A.length → 8 < singles A ∧ 8*A.length < bill A + 16) := by
  obtain ⟨Z,z,q⟩ := select p
  have h := List.all_eq_true.mp table Z z
  unfold ok at h
  have f := of_decide_eq_true h
  have e := p.length_eq
  rw [List.length_append, show C.length = 5 by rfl] at e
  have g := funext (permTally q)
  unfold singles bill load inner at f ⊢
  rw [g,q.length_eq] at f
  exact f a (by omega)

private theorem side (s : Side) :
    overlap none s ≤ 2 := by
  cases s with
  | one i | omitOne i => revert i; decide

private theorem volume (b : Box 3) : mass whole (hit b) ≤ 8 := by
  rw [mass_hit]
  have a := Nat.mul_le_mul (side b.1) (Nat.mul_le_mul (side b.2.1) (side b.2.2.1))
  simpa [whole,vol] using a

theorem wide {A B U} (s : Split C A B U) : 2 ≤ U.length ∧
    8*A.length < bill A + 8*U.length := by
  have a := s.left
  have ⟨j,k⟩ := valid s.perm (by omega) s.right
  have e : singles A = mass whole (tally U) := congrArg (mass whole) (funext s.odd)
  have l : 0 < U.length := by
    cases U with
    | nil => have q : singles A = 0 := e.trans (by decide);omega
    | cons => simp
  obtain ⟨m,r⟩ := k (by omega)
  have y : 2 ≤ U.length := by
    rcases (show U.length = 1 ∨ 2 ≤ U.length by omega) with p|p
    · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp p
      rw [show tally [b] = hit b by funext t;simp [tally]] at e
      have := volume b
      omega
    · exact p
  omega

theorem prime : PrimeList C := by
  intro A B U h s
  have := (wide s).1
  omega

theorem rigid : Rigid C := by
  intro A B U s
  have a := (wide s).2
  have z (t) : tally A t ≤ 2 := by
    have q := rooted.hits t
    rw [permTally s.perm,Cycle.count_join] at q
    omega
  have y := internal z
  rw [show 2^3 = 8 by rfl] at y ⊢
  omega

theorem counterexample : Obstruction C [v] :=
  ⟨rooted,rfl,prime,rigid,excess.1,dense rooted (by decide) excess.1⟩

end Ternary.DawnFind
