import Ternary.DawnFindTail
namespace Ternary.DawnFind
open Lower CometCore Chart
set_option maxHeartbeats 2000000

variable {d : Nat} {A : List (Box d)} {w : Box d}

def repair (P : List (Box d)) := ∃ U : List (Box d), U.length ≤ 1 ∧
  ∀ t, tally P t % 2 = tally U t

theorem noBlock (h : PrimeList A) (P Q : List (Box d)) (p : 2 ≤ P.length)
    (q : 2 ≤ Q.length) (s : (w :: A).Perm (P ++ Q)) (m : repair P) (r : w ∈ Q) : False := by
  obtain ⟨U,u,g⟩ := m
  obtain ⟨R,S,rfl⟩ := List.mem_iff_append.mp r
  have e : A.Perm (P ++ (R ++ S)) :=
    ((s.trans (List.perm_middle.append_left P)).trans List.perm_middle).cons_inv
  rw [List.length_append,List.length_cons] at q
  exact h P (R++S) U u ⟨e,by omega,by rw [List.length_append];omega,g⟩

theorem noPair (h : PrimeList A) (e : ∀ t, tally (w::A) t % 2 = 0)
    (P Q : List (Box d)) (p : 2 ≤ P.length)
    (q : 2 ≤ Q.length) (s : (w::A).Perm (P ++ Q)) (m : repair P) : False := by
  rcases List.mem_append.mp (s.mem_iff.mp (List.mem_cons_self ..)) with r|r
  · apply noBlock h Q P q p (s.trans List.perm_append_comm) _ r
    obtain ⟨U,u,g⟩ := m
    refine ⟨U,u,fun t => ?_⟩
    have x := e t
    rw [permTally s,Cycle.count_join] at x
    have := g t;omega
  exact noBlock h P Q p q s m r

private theorem differ (a b : Side) (e : ∃ i, a.hit i = b.hit i) :
    (∀ i, (a.hit i + b.hit i) % 2 = 0) ∨
    ∃ k : Fin 6, ∀ i, (a.hit i + b.hit i) % 2 = (symbol k).hit i := by
  cases a with
  | one j | omitOne j =>
    cases b with
    | one k | omitOne k => revert j k;decide

theorem two (a b : Box d) (i : Fin d) (e : vanishes [a,b] i)
    (h : ∃ k, (axis a i).hit k = (axis b i).hit k) : repair [a,b] := by
  have g (t : Point d) : tally [a,b] t % 2 =
      (((axis a i).hit (axis t i) + (axis b i).hit (axis t i)) % 2) * tail a t i := by
    have z := e t
    have u := tailBit a t i
    have v := tailBit b t i
    change (tail a t i + tail b t i) % 2 = 0 at z
    simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [extract a t i,extract b t i,show tail b t i = tail a t i by omega]
    rcases (show tail a t i=0 ∨ tail a t i=1 by omega) with r|r <;>simp [r]
  rcases differ _ _ h with z|⟨k,z⟩
  · exact ⟨[],by simp,fun t => by rw [g,z,Nat.zero_mul];rfl⟩
  exact ⟨[put a i (symbol k)],by simp,fun t => by rw [g,z,←install];simp [tally]⟩

theorem three (a b c : Box d) (i : Fin d) (e : vanishes [a,b,c] i)
    (h : axis a i = axis b i) : repair [a,b] := by
  refine ⟨[put c i (axis a i)],by simp,fun t => ?_⟩
  have z := e t
  have u := tailBit c t i
  change (tail a t i + (tail b t i + tail c t i)) % 2 = 0 at z
  simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [extract a t i,extract b t i,install,←h,←Nat.mul_add]
  have g (s : Side) (j : Fin 3) : s.hit j = 0 ∨ s.hit j = 1 := by
    cases s <;> simp [Side.hit] <;> grind
  rcases g (axis a i) (axis t i) with j|j <;>rw [j] <;>simp <;>omega

theorem reorder (i : Fin d) (a b c : Box d) (e : vanishes [a,b,c] i)
    (h : axis a i = axis b i ∨ axis b i = axis c i ∨ axis a i = axis c i) :
    ∃ x y z, [a,b,c].Perm [x,y,z] ∧ repair [x,y] := by
  rcases h with r|r|r
  · exact ⟨a,b,c,List.Perm.refl _,three a b c i e r⟩
  · refine ⟨b,c,a,(List.perm_middle (l₁:=[b,c]) (l₂:=[]) (a:=a)).symm,three b c a i ?_ r⟩
    intro t
    have z := e t
    simp [total] at z ⊢
    omega
  · refine ⟨a,c,b,(List.Perm.swap c b []).cons a,three a c b i ?_ r⟩
    intro t
    have z := e t
    simp [total] at z ⊢
    omega

end Ternary.DawnFind
