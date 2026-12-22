import Ternary.DawnFindPair
namespace Ternary.DawnFind
open Lower CometCore Chart
set_option maxHeartbeats 2000000

variable {d : Nat} {A : List (Box d)} {w : Box d}

private theorem focusBlocked (p : PrimeList A) (n : A.length = 4)
    (e : ∀ t, tally (w::A) t % 2 = 0) (i : Fin d) (F R : List (Box d))
    (s : (w::A).Perm (F ++ R)) (y : vanishes F i)
    (u : useful (F.map (heads i)) = true) : False := by
  have k := s.length_eq
  rw [List.length_append,List.length_cons,n] at k
  match F with
  | [] => contradiction
  | [a] =>
    obtain ⟨t,h⟩ := attained a
    have q := y t
    change tail a t i % 2 = 0 at q
    have := tailBit a t i
    rw [extract a t i,show tail a t i = 0 by omega,Nat.mul_zero] at h
    contradiction
  | [a,b] =>
    apply noPair p e [a,b] R (by simp) (by simp at k;omega) s
    apply two a b i y
    simpa [useful,heads] using u
  | [a,b,c] =>
    obtain ⟨x,y,z,hx,hp⟩ := reorder i a b c y (by simpa [useful,heads] using u)
    exact noPair p e [x,y] (z::R) (by simp) (by simp at k;rw [List.length_cons];omega)
      (s.trans (hx.append_right R)) hp
  | _::_::_::_::_ => contradiction

private theorem common (p : PrimeList A) (n : A.length = 4)
    (e : ∀ t, tally (w::A) t % 2 = 0) (i : Fin d) :
    ∀ b ∈ A, axis w i = axis b i := by
  have no (r) : useful (((w::A).map (heads i)).filter (focus r)) ≠ true := by
    rw [List.filter_map]
    exact focusBlocked p n e i _ _ (List.filter_append_perm _ _).symm (visible _ i r e)
  match A with
  | [] | [_] | [_,_] | [_,_,_] => simp at n
  | a :: b :: c :: f :: t =>
    have y : t = [] := by simpa using n
    subst t
    have g := axisTable (heads i w) (heads i a) (heads i b) (heads i c) (heads i f)
    unfold pass at g
    rcases (Bool.or_eq_true _ _).mp g with q|q
    · have z := of_decide_eq_true q
      unfold heads at z
      intro x h
      simp at h;grind
    · obtain ⟨r,_,u⟩ := List.any_eq_true.mp q
      exact False.elim (no r u)

private theorem axisExt {b c : Box d} (h : ∀ i, axis b i = axis c i) : b = c := by
  induction d with
  | zero => cases b;cases c;rfl
  | succ n ih =>
    have a : b.1 = c.1 := h 0
    have u : b.2 = c.2 := ih (fun i => h i.succ)
    exact Prod.ext a u

/-- Closed five-occurrence families always have a removable pair.
No bound on the number of coordinates is needed. -/
theorem reducible (h : Rooted A [w]) (n : A.length = 4) : ¬PrimeList A := by
  intro p
  have e (t) : tally (w::A) t % 2 = 0 := by
    have y := h.odd t
    simp [tally] at y ⊢;omega
  have all (b) (m : b ∈ A) : b = w :=
    axisExt (fun i => (common p n e i b m).symm)
  obtain ⟨t,q⟩ := attained w
  have y := total_le A (fun _ => 1) (fun b => hit b t)
    (fun b m => by rw [all b m,q];omega)
  rw [total_const,n] at y
  change 1*4 ≤ tally A t at y
  have := h.hits t
  omega

theorem noFour {C V : List (Box d)} (h : Obstruction C V) (n : C.length = 4) : False := by
  obtain ⟨a,e,p,_⟩ := h
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp e
  exact reducible a n p

end Ternary.DawnFind
