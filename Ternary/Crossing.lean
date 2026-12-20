import Ternary.FeedbackCore

/-! Individual lines, rather than whole directions, must reinforce one
another at actual intersections. Counts are of contacts, with repeated
directions permitted at distinct positions. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i : Fin d} {c : Window d}

def intense (L : List (Box d)) (i : Fin d) (c : Window d) :=
  serves L i c ∧ 9 ≤ allAt i (crowd L) c ∧
    ∃ u, count L (put c i u) = 0 ∧ crowd L (put c i u) = 1

noncomputable def extra (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if intense L i c then 1 else 0

noncomputable def hot (L : List (Box d)) (c : Window d) :=
  sumI (fun j => extra L j c)

theorem same (L : List (Box d)) (i : Fin d) (c : Window d) (u : Cut) :
    extra L i (put c i u) = extra L i c ∧ vote L (put c i u) i = vote L c i := by
  classical
  have he : serves L i (put c i u) ↔ serves L i c :=
    ⟨fun e => by simpa only [put_twice,put_back] using keep e (axis c i),fun e => keep e u⟩
  have eq : intense L i (put c i u) ↔ intense L i c := by simp [intense,he,allAt,put_twice]
  simp [extra,vote,eq,he]

theorem part (L : List (Box d)) (i : Fin d) (c : Window d) :
    extra L i c ≤ vote L c i := by
  by_cases hi : intense L i c
  · simp [extra,vote,hi,hi.1]
  simp [extra,hi]

noncomputable def tariffs (h : Double L) : Prices L where
  fee i c := 2*vote L c i + extra L i c
  same i c u := by rw [(same L i c u).1,(same L i c u).2]
  odd i c e := by
    by_cases hi : serves L i c
    · exact hi.1.1
    have := part L i c
    simp [vote,hi] at this e
    omega
  live c z := by
    obtain ⟨i,hi⟩ := live_at h z
    apply Nat.lt_of_lt_of_le _ (sumI_ge (fun i => 2*vote L c i + extra L i c) i)
    simp [vote,hi]; omega

theorem unique_one (h : Double L) (z : count L c = 0) (e : intense L i c) :
    crowd L c = 1 := by
  obtain ⟨hi,_,u,hu,one⟩ := e
  obtain ⟨a,b,v,_,_,he⟩ := arrange (fun _ => 0) (axis c i)
  have x := he (fun y => emptyAt L (put c i y))
  have hx := odd_unique h i c hi.1.1
  rw [put_back] at x
  unfold allAt at hx
  rw [← x] at hx
  simp only [emptyAt,z,ite_true] at hx
  have t := he (fun y => if y = u then 1 else 0)
  have y : ∀ k : Cut, sum4 (fun y => if y = k then 1 else 0) = 1 := by
    intro k; cases k with
    | none => decide
    | some n => revert n; decide
  rw [y] at t
  have ee : axis c i = u := by grind
  rw [← ee,put_back] at one
  exact one

private theorem totals (h : Double L) (c : Window d) :
    (tariffs h).mass c = 2*crowd L c + hot L c := by
  simp only [Prices.mass,tariffs,sumI_add,sumI_mul,hot,crowd]

private theorem row (h : Double L) (hi : serves L i c) :
    allAt i (tariffs h).mass c = 2*allAt i (crowd L) c + allAt i (hot L) c ∧
    allAt i (hot L) c + 4 ≤ allAt i (crowd L) c + 4 * extra L i c := by
  have aux (u : Cut) : hot L (put c i u) + 1 ≤ crowd L (put c i u) + extra L i c := by
    let v := put c i u
    have each (j : Fin d) :
        extra L j v + (if j=i then 1 else 0) ≤
        vote L v j + extra L i c * (if j=i then 1 else 0) := by
      by_cases e : j=i
      · subst j
        have a : vote L v i = 1 := ite_eq_left (keep hi u)
        rw [a,(same L i c u).1]; simp [Nat.add_comm]
      simpa [e] using part L j v
    have := sumI_mono each
    rw [sumI_add,sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at this
    exact this
  have := aux none; have := aux (some 0); have := aux (some 1); have := aux (some 2)
  simp only [allAt,sum4,sum3,totals]
  constructor <;> omega

/-- R is the number of transverse productive lines meeting the chosen line.
H counts only those transverse lines that are themselves intense. -/
def cluster (L : List (Box d)) (c : Window d) (i : Fin d) :=
  count L c = 0 ∧ crowd L c = 1 ∧ intense L i c ∧ sumI (rival L i c) = 4 ∧
    ∃ R H : Nat, allAt i (crowd L) c = 4 + R ∧ allAt i (hot L) c = 4 + H ∧
      7 ≤ R ∧ R ≤ 8 ∧ H ≤ R ∧ 19 ≤ 2*R + H ∧ 3 ≤ H

private theorem focus (h : Double L) (w : Five L) (z : count L c = 0) (hi : serves L i c)
    (fail : 10*(tariffs h).mass c < allAt i (tariffs h).mass c) : cluster L c i := by
  have a := joint_count hi
  have b := pressure c hi z
  have := w i
  have := crowd_size w hi
  obtain ⟨e,f⟩ := row h hi
  rw [e,totals] at fail
  have q : hot L c ≤ crowd L c := sumI_mono fun j => part L j c
  have ex : extra L i c ≤ hot L c := sumI_ge (fun j => extra L j c) i
  have hoti : intense L i c := by
    apply Classical.byContradiction; intro no
    rw [show extra L i c = 0 from ite_eq_right no] at f
    have t : crowd L c = 1 := by omega
    exact no ⟨hi,by omega,axis c i,by rw [put_back]; exact ⟨z,t⟩⟩
  have eq : extra L i c = 1 := ite_eq_left hoti
  have t := unique_one h z hoti
  refine ⟨z,t,hoti,by omega,allAt i (crowd L) c - 4, allAt i (hot L) c - 4,?_⟩
  omega

theorem crossing (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ c i, cluster L c i := by
  obtain ⟨c,z,fail⟩ := Prices.crowded h small (tariffs h)
  apply Classical.byContradiction; intro no
  have localBound (i : Fin d) :
      (tariffs h).fee i c * allAt i (tariffs h).mass c ≤
        10*(tariffs h).mass c * (tariffs h).fee i c := by
    by_cases hi : serves L i c
    · rw [Nat.mul_comm]
      apply Nat.mul_le_mul_right
      exact Nat.le_of_not_lt fun e => no ⟨c,i,focus h w z hi e⟩
    have ex := part L i c
    simp [vote,hi] at ex
    simp [tariffs,ex,vote,hi]
  have s := sumI_mono localBound
  rw [sumI_mul] at s
  change (tariffs h).contacts c ≤ 10*(tariffs h).mass c * (tariffs h).mass c at s
  rw [Nat.mul_assoc,← Nat.pow_two] at s
  exact Nat.not_le_of_lt fail s

end Ternary.Active.Refine
