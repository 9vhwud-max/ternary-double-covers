import Ternary.TiliaFrontier

/-! Choose disjoint small omission classes, including the tie in dimension three. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

def Separate (I : Ax) (L : Fam) (z : W) :=
  ∀ i ∈ I, ∀ k ∈ I, i ≠ k → ∀ w ∈ L, w i = z i → w k ≠ z k

theorem avoids (I : Ax) (b x : W) :
    hitOn I b x = 1 ↔ ∀ i ∈ I, b i ≠ x i := by
  induction I with
  | nil => simp [hitOn]
  | cons i I ih =>
    by_cases e : b i = x i <;> simp [hitOn,e,ih]

theorem constant (I : Ax) (x : W) (v : Nat) :
    censusOn I (fun _ => v) x = v*3^I.length := by
  induction I generalizing x with
  | nil => simp [censusOn]
  | cons i I ih =>
    simp only [censusOn,sum3,ih,List.length_cons,Nat.pow_succ,←Nat.mul_assoc];omega

theorem miss (s : Normal I L) (h : Valid I L) (d : I.Nodup) (n : I.length = 3) :
    ∃ z, freq I L z = 0 := by
  apply Classical.byContradiction;intro no
  have e : freq I L = fun _ => 2 := by
    funext t;exact (h t).resolve_left (fun v => no ⟨t,v⟩)
  have q := wt_freq I d L
  unfold FiberPair.weight at q
  rw [e,constant,s.2.1,n] at q
  contradiction

def matchesAt (z w : W) (i : Nat) := if w i = z i then 1 else 0

theorem hits_sum (z : W) (L : Fam) (I : Ax) :
    total L (fun w => total I (matchesAt z w)) = total I (fun i => size L i (z i)) := by
  induction I with
  | nil => simp [total_const]
  | cons i I ih =>
    have u : total L (fun w => matchesAt z w i) = size L i (z i) := by
      clear ih
      induction L with
      | nil => rfl
      | cons b B r =>
        by_cases a : b i = z i <;> simp [total_cons,matchesAt,size,part,a] at * <;> omega
    simp only [total_cons,total_plus,u,ih]

theorem exists_match (r : freq I L z = 0) (hw : x ∈ L) :
    ∃ i ∈ I, x i = z i := by
  apply Classical.byContradiction;intro no
  have u := (avoids I x z).2 (fun i hi eq => no ⟨i,hi,eq⟩)
  have := inside hw I z;omega

theorem one_match (hx : x i = z i) (hi : i ∈ I) :
    1 ≤ total I (matchesAt z x) := by
  rw [total_perm (bring hi),total_cons,show matchesAt z x i = 1 by simp [matchesAt,hx]]
  omega

theorem distinct (s : Normal I L) (c : Centres I L z) (r : freq I L z = 0) :
    Separate I L z := by
  have u := hits_sum z L I
  rw [total_eq (S:=I) (f:=fun i => size L i (z i)) (g:=fun _ => 2) (fun i hi => c i hi),total_const] at u
  intro i hi k hk ne w hw wi wk
  have q (x) (hx : x ∈ L) : 1 ≤ total I (matchesAt z x) := by
    obtain ⟨_,a,b⟩ := exists_match r hx
    exact one_match b a
  have b : 1 < total I (matchesAt z w) := by
    rw [total_perm (bring hi),total_cons,show matchesAt z w i = 1 by simp [matchesAt,wi]]
    have := one_match wk (erase_in ne.symm hk);omega
  have e := Tilia.strict (f:=fun _ => 1) (g:=fun x => total I (matchesAt z x)) q hw b
  rw [u,total_const,s.2.1] at e
  omega

theorem choose (s : Normal I L) (h : Valid I L) (d : I.Nodup) :
    ∃ z, Centres I L z ∧ Separate I L z := by
  by_cases n : 4 ≤ I.length
  · obtain ⟨z,c⟩ := s.centres
    have g : Children I L := fun j hj t => classify (h.slice d hj t) (d.erase j)
    exact ⟨z,c,fun _ hi _ hk ik _ hw wi => c.disjoint s h d n g hk hi ik hw wi⟩
  have v : I.length = 3 := by have := s.1;omega
  obtain ⟨z,a⟩ := miss s h d v
  have c : Centres I L z := by
    intro i hi
    obtain ⟨t,b,w⟩ := s.2.2 i hi
    by_cases eq : z i = t
    · rw [eq];exact b
    have := w _ eq;omega
  exact ⟨z,c,distinct s c a⟩

end Ternary.Oriole
