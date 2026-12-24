import Ternary.SoraHub

/-! Rank-one contributions to a three-axis section are even. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def stem (L : List (Box d)) (s : Fin d) (u : Z) :=
  total L fun b => if pairs b = 1 then touch b s u else 0

theorem Hub.stem_even (H : Hub L s o) (u : Z) : stem L s u % 2 = 0 := by
  cases d with
  | zero => exact Fin.elim0 s
  | succ d =>
    have p := even (restrict_double H.double s u)
    rw [freq_zero] at p
    suffices stem L s u = C (restrictList L s u) 0 by rwa [this]
    unfold stem C
    rw [restrict_total]
    apply same
    intro b hb
    have q : pairs b = pairs (shrink b s) + wide b s := pairs_shrink b s
    have := wide_bit b s
    have := H.positive hb
    have := H.main hb
    split <;> split <;> first | omega | simp

/-- The part of the three-cut point count from the star. -/
def early (b : Box d) (i j k : Fin d) (v u w : Z) :=
  if pairs b = 1 ∧ wide b i + wide b j + wide b k = 1 then
    touch b i v * touch b j u * touch b k w else 0

theorem early12 (b : Box d) (i j k : Fin d) (v u w : Z) :
    early b i j k v u w = early b j i k u v w := by
  unfold early; rw [Nat.add_comm (wide b i),Nat.mul_comm (touch b i v)]

theorem early23 (b : Box d) (i j k : Fin d) (v u w : Z) :
    early b i j k v u w = early b i k j v w u := by
  unfold early
  rw [Nat.add_right_comm (wide b i),Nat.mul_right_comm (touch b i v)]

private theorem stem_first (H : Hub L s o) (sj : s ≠ j) (sk : s ≠ k)
    (q : Xij L s j = 0) (r : Xij L s k = 0) (v u w : Z) :
    total L (fun b => early b s j k v u w) % 2 = 0 := by
  rw [Xij_symm] at q r
  have a : total L (fun b => early b s j k v u w) =
      ((if u=o j then 1 else 0)*(if w=o k then 1 else 0))*stem L s v := by
    unfold stem
    rw [← total_scale]
    apply same; intro b hb
    unfold early
    by_cases e : pairs b = 1
    · simp only [e,H.main hb e,H.thin hb e sj.symm,H.thin hb e sk.symm,
        H.fixed hb e sj.symm q,H.fixed hb e sk.symm r,Nat.add_zero,
        and_self,ite_true]
      rw [Nat.mul_assoc,Nat.mul_comm]
    · simp [e]
  rw [a,Nat.mul_mod,H.stem_even]; simp

/-- Requiring isolation only at the centre, when present. -/
def Quiet (L : List (Box d)) (s i j k : Fin d) : Prop :=
  (i=s → Xij L i j = 0 ∧ Xij L i k = 0) ∧
  (j=s → Xij L i j = 0 ∧ Xij L j k = 0) ∧
  (k=s → Xij L i k = 0 ∧ Xij L j k = 0)

theorem early_even (H : Hub L s o) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (q : Quiet L s i j k) (v u w : Z) :
    total L (fun b => early b i j k v u w) % 2 = 0 := by
  by_cases e : i=s
  · subst i
    exact stem_first H ij ik (q.1 rfl).1 (q.1 rfl).2 v u w
  by_cases f : j=s
  · subst j
    obtain ⟨a,b⟩ := q.2.1 rfl
    rw [Xij_symm] at a
    simp only [early12 _ i s]
    exact stem_first H ij.symm jk a b u v w
  by_cases g : k=s
  · subst k
    obtain ⟨a,b⟩ := q.2.2 rfl
    rw [Xij_symm] at a b
    simp only [early23 _ i j s, early12 _ i s]
    exact stem_first H ik.symm jk.symm a b w v u
  suffices total L (fun b => early b i j k v u w) = 0 by rw [this]
  apply vanish; intro b hb
  unfold early
  by_cases a : pairs b = 1
  · simp [H.thin hb a e,H.thin hb a f,H.thin hb a g]
  · simp [a]

theorem after_even (H : Hub L s o) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (q : Quiet L s i j k) (v u w : Z) (G : Box d → Nat)
    (p : ∀ b ∈ L, pairs b ≠ 1 → G b =
      if pairs b = wide b i + wide b j + wide b k then 1 else 0)
    (r : ∀ b ∈ L, pairs b = 1 → G b = 0) :
    total L (fun b => G b * touch b i v * touch b k w * touch b j u) % 2 = 0 := by
  have e : dots L i j k v u w = total L (fun b => early b i j k v u w) +
      total L (fun b => G b * touch b i v * touch b k w * touch b j u) := by
    unfold dots
    rw [← total_plus]
    apply same; intro b hb
    unfold early
    by_cases a : pairs b = 1
    · simp [r b hb a,a,eq_comm]
    · simp only [p b hb a,a,false_and,ite_false,Nat.zero_add]
      split <;> simp [Nat.mul_right_comm (touch b i v)]
  have := early_even H ij ik jk q v u w
  have := dots_even H.double ij ik jk v u w
  omega

end Ternary.Sora
