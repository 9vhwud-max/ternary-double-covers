import Ternary.SoraStripes

/-! A full row needs three completions, spread over all three opposite omissions. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def Full (L : List (Box d)) (i j k : Fin d) (v : Z) :=
  ∀ w, row L i k j v w % 2 = 1

def Hot (L : List (Box d)) (o : Fin d → Z) (i j k : Fin d) :=
  ∃ v, v ≠ o i ∧ Full L i j k v

def Change (L : List (Box d)) (o : Fin d → Z) (i j k : Fin d) :=
  ∃ v v' w, v ≠ o i ∧ v' ≠ o i ∧ row L i k j v w % 2 ≠ row L i k j v' w % 2

noncomputable def price (L : List (Box d)) (o : Fin d → Z) (i j k : Fin d) : Nat := by
  classical
  exact if Hot L o i j k then 2 else if Change L o i j k then 1 else 0

theorem price_cap (L : List (Box d)) (o : Fin d → Z) (i j k : Fin d) :
    price L o i j k ≤ 2 := by unfold price; split <;> first | omega | split <;> omega

theorem price_hot (e : Hot L o i j k) : price L o i j k = 2 := by
  unfold price; rw [ite_eq_left e]

theorem mul_le_hit (b : Box d) (i : Fin d) (v : Z) (n : Nat) : n * touch b i v ≤ n := by
  rcases hit_bit b i v with a|a <;> simp [a]

theorem drop_hit (L : List (Box d)) (F : Box d → Nat) (i j : Fin d) (v u : Z) :
    total L (fun b => F b * touch b i v * miss b j u) ≤ absent L F j u := by
  apply total_le; intro b _
  rw [Nat.mul_right_comm]; exact mul_le_hit b i v _

theorem Block.full_stripe (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    {v : Z} (hv : v ≠ o i) (h : Full L i j k v) (u : Z) :
    1 ≤ total L (fun b => cube i j k b * touch b i v * miss b j u) := by
  by_cases t : total L (fun b => cube i j k b * touch b i v * miss b j u) = 0
  · let F := fun b => pair i j b * touch b i v * miss b j u
    have p : total L F = 1 := P.one_per_stripe H v hv u
    have r : sum3 (freqAt L F k) = (1+0)*total L F := by
      apply mass_at; intro b hb
      exact pair_out ik jk P.ne (by intro e; simp [F,e] at hb)
    have q (w : Z) : freqAt L F k w % 2 = 1 :=
      (P.bare H ik jk off v u t w).symm.trans (h w)
    have := q 0; have := q 1; have := q 2; unfold sum3 at r; omega
  · omega

theorem Block.full_size (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    {v : Z} (hv : v ≠ o i) (h : Full L i j k v) :
    3 ≤ freqAt L (cube i j k) i v := by
  let F := fun b => cube i j k b * touch b i v
  have p : ∀ u, 1 ≤ absent L F j u := P.full_stripe H ik jk off hv h
  have q := absent_sum L F j (fun b e =>
    cube_second (i := i) (k := k) (by intro t; simp [F,t] at e))
  have := p 0; have := p 1; have := p 2
  change 3 ≤ total L F; unfold sum3 at q; omega

theorem Block.hot_size (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (h : Hot L o i j k) : 3 ≤ count L i j k := by
  obtain ⟨v,hv,t⟩ := h
  have := P.full_size H ik jk off hv t
  have := split_total L (cube i j k) i v
  unfold count; omega

theorem Block.twin_size (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (Q : Block L s j i) (h : Hot L o i j k) (g : Hot L o j i k) : 4 ≤ count L i j k := by
  obtain ⟨v,hv,t⟩ := h
  obtain ⟨u,hu,r⟩ := g
  have := P.full_size H ik jk off hv t
  have a := Nat.le_trans (Q.full_stripe H jk ik (P.out k jk.symm) hu r v) (drop_hit L _ _ _ _ _)
  rw [cube12 j i] at a
  have := split_total L (cube i j k) i v
  unfold count; omega

end Ternary.Sora
