import Ternary.SoraHeat

/-! Nonconstant cold rows and the joint price of a matched triple. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

theorem Block.same_pair (P : Block L s i j) (H : Hub L s o) {v u : Z}
    (hv : v ≠ o i) (hu : absent L (pair i j) j u = 1) (hb : b ∈ L) :
    pair i j b * touch b i v * miss b j u = pair i j b * miss b j u := by
  apply flawless (F := fun b => pair i j b * touch b i v * miss b j u)
    (G := fun b => pair i j b * miss b j u) _ _ hb
  · intro a _
    rw [Nat.mul_right_comm]
    exact mul_le_hit a i v _
  · exact (P.one_per_stripe H v hv u).trans hu.symm


/-- A changing stripe must meet the anchor on the first axis. -/
def band (L : List (Box d)) (i j k : Fin d) (a u : Z) :=
  total L (fun b => cube i j k b * touch b i a * miss b j u)

theorem anchor_miss (b : Box d) (i : Fin d) (h : wide b i = 1) {a : Z}
    (e : touch b i a = 0) (v : Z) (hv : v ≠ a) : touch b i v = 1 := by
  unfold wide at h; unfold touch at e ⊢
  cases t : axis b i <;> simp [t,isPair,Side.hit] at h e ⊢ <;> grind

theorem Block.stable (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0) {u : Z} (hu : absent L (pair i j) j u = 1)
    (e : band L i j k (o i) u = 0) : ¬ Change L o i j k := by
  have q (v w : Z) (hv : v ≠ o i) :
      row L i k j v w % 2 =
        total L (fun b => layers i j k b * miss b j u * touch b k w) % 2 := by
    rw [P.stripe H ik jk off v u w]
    apply congrArg (· % 2); apply same; intro b hb
    have t := term hb (fun b => cube i j k b * touch b i (o i) * miss b j u)
    change cube i j k b * touch b i (o i) * miss b j u ≤ band L i j k (o i) u at t
    rw [e] at t
    have a : cube i j k b * touch b i v * miss b j u = cube i j k b * miss b j u := by
      by_cases c : cube i j k b = 0
      · simp [c]
      by_cases r : miss b j u = 0
      · simp [r]
      have z : touch b i (o i) = 0 := by
        have := Nat.eq_zero_of_le_zero t; simp only [Nat.mul_eq_zero] at this; grind
      rw [anchor_miss b i (cube_first c) z v hv,Nat.mul_one]
    unfold layers
    rw [Nat.add_mul,Nat.add_mul,P.same_pair H hv hu hb,a,← Nat.add_mul]
  rintro ⟨v,t,w,hv,ht,g⟩
  exact g ((q v w hv).trans (q t w ht).symm)

theorem Block.change_forces (P : Block L s i j) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) (off : Xij L j k = 0)
    (h : Change L o i j k) (u : Z) :
    2 ≤ absent L (pair i j) j u + band L i j k (o i) u := by
  have x := P.all_omissions H u
  by_cases a : absent L (pair i j) j u = 1
  · have t : band L i j k (o i) u ≠ 0 := fun e => P.stable H ik jk off a e h
    omega
  · omega

theorem Block.change_size (P : Block L s i j) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) (off : Xij L j k = 0)
    (h : Change L o i j k) : 6 ≤ Xij L i j + count L i j k := by
  have b (u : Z) : 2 ≤ absent L (pair i j) j u + absent L (cube i j k) j u :=
    Nat.le_trans (P.change_forces H ik jk off h u)
      (Nat.add_le_add_left (drop_hit L (cube i j k) i j (o i) u) _)
  have a := P.pair_missing
  have t := absent_sum L (cube i j k) j (fun _ => cube_second)
  unfold sum3 at a t; have := b 0; have := b 1; have := b 2
  unfold count; omega

theorem two_bands (L : List (Box d)) (i j k : Fin d) (a u : Z) :
    band L i j k a u + band L j i k u a ≤ count L i j k := by
  unfold band count; rw [cube12 j i,← total_plus]
  apply total_le; intro b _
  rcases hit_bit b i a with p|p <;> rcases hit_bit b j u with q|q <;> simp [miss,p,q]

theorem Block.twin_change (P : Block L s i j) (Q : Block L s j i) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) (h : Change L o i j k) (r : Change L o j i k) :
    2 ≤ count L i j k := by
  have t := P.change_size H ik jk (Q.out k ik.symm) h
  have := P.cap
  by_cases z : Xij L i j = 5
  · have a := P.change_forces H ik jk (Q.out k ik.symm) h (o j)
    have b := Q.change_forces H jk ik (P.out k jk.symm) r (o i)
    have c : Xij L j i = 5 := (Xij_symm L _ _).trans z
    rw [P.singleton H z] at a
    rw [Q.singleton H c] at b
    have := two_bands L i j k (o i) (o j); omega
  · omega

theorem Block.single_cost (P : Block L s i j) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) (off : Xij L j k = 0) :
    price L o i j k ≤ count L i j k := by
  have := P.cap
  unfold price; split
  · next h => have := P.hot_size H ik jk off h; omega
  · split
    · next h => have := P.change_size H ik jk off h; omega
    · omega

/-- Both directions spend from one supply of actual rank-three boxes. -/
theorem Block.budget (P : Block L s i j) (Q : Block L s j i) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) :
    price L o i j k + price L o j i k ≤ count L i j k := by
  have e : count L j i k = count L i j k := by unfold count; rw [cube12 j i]
  have a := P.hot_size H ik jk (Q.out k ik.symm)
  have b := Q.hot_size H jk ik (P.out k jk.symm)
  have c := P.twin_size H ik jk (Q.out k ik.symm) Q
  have x := P.single_cost H ik jk (Q.out k ik.symm)
  have y := Q.single_cost H jk ik (P.out k jk.symm)
  unfold price at x y ⊢
  split
  · next h =>
      split
      · next g => have := c h g; omega
      · have := a h; split <;> omega
  · split
    · next h =>
        split
        · next g => have := b g; omega
        · split
          · next g => have := P.twin_change Q H ik jk h g; omega
          · grind
    · grind

end Ternary.Sora
