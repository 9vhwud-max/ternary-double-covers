import Ternary.SoraCross

/-! Comparing a two-cut rank-one row with every omission stripe of its mate. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def layers (i j k : Fin d) (b : Box d) := pair i j b + cube i j k b

theorem Block.only (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (hb : b ∈ L) (e : pairs b ≠ 1) :
    layers i j k b = if pairs b = wide b i + wide b j + wide b k then 1 else 0 := by
  have r := H.positive hb
  have x : ¬ (pairs b = 2 ∧ wide b i = 1 ∧ wide b k = 1) :=
    fun a => forbid ik (P.out k jk.symm) hb a.1 a.2.1 a.2.2
  have y : ¬ (pairs b = 2 ∧ wide b j = 1 ∧ wide b k = 1) :=
    fun a => forbid jk off hb a.1 a.2.1 a.2.2
  have := wide_bit b i; have := wide_bit b j; have := wide_bit b k
  unfold layers pair cube; split <;> split <;> split <;> omega

theorem Block.face_row (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (v w : Z) : row L i k j v w = face L (layers i j k) i k v w := by
  apply same; intro b hb
  rw [ite_eq_right (show ¬(j=i ∨ j=k) from fun a => a.elim P.ne.symm jk)]
  have x : ¬ (pairs b = 2 ∧ wide b j = 1 ∧ wide b k = 1) :=
    fun a => forbid jk off hb a.1 a.2.1 a.2.2
  have y : ¬ (pairs b = 1 ∧ wide b j = 1) := by
    rintro ⟨a,c⟩; have := H.thin hb a P.right; omega
  have := wide3 b P.ne ik jk
  have := wide_bit b i; have := wide_bit b k
  rcases wide_bit b j with p|p
  · simp [layers,pair,cube,p]
  · have q : layers i j k b = if pairs b = wide b i + wide b k + 1 then 1 else 0 := by
      unfold layers pair cube; split <;> split <;> split <;> omega
    rw [q,p]; split <;> simp

theorem Block.stripe (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (v u w : Z) : row L i k j v w % 2 =
      total L (fun b => layers i j k b * touch b i v * miss b j u * touch b k w) % 2 := by
  have q : Quiet L s i j k :=
    ⟨fun e => (P.left e).elim,fun e => (P.right e).elim,
      fun _ => ⟨P.out k jk.symm,off⟩⟩
  have t := after_even H P.ne ik jk q v u w (layers i j k)
    (fun _ hb => P.only H ik jk off hb) (fun b _ e => by simp [layers,pair,cube,e])
  have e : face L (layers i j k) i k v w =
      total L (fun b => layers i j k b * touch b i v * touch b k w * touch b j u) +
      total L (fun b => layers i j k b * touch b i v * miss b j u * touch b k w) := by
    unfold face; rw [← total_plus]
    apply same; intro b _
    rw [Nat.mul_right_comm _ (miss b j u),← Nat.left_distrib,split_hit,Nat.mul_one]
  rw [P.face_row H ik jk off]; omega

theorem Block.bare (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (v u : Z)
    (z : total L (fun b => cube i j k b * touch b i v * miss b j u) = 0) (w : Z) :
    row L i k j v w % 2 =
      total L (fun b => pair i j b * touch b i v * miss b j u * touch b k w) % 2 := by
  rw [P.stripe H ik jk off v u w]
  apply congrArg (· % 2); apply same; intro b hb
  have q := term hb (fun b => cube i j k b * touch b i v * miss b j u)
  rw [z] at q
  simp only [layers,Nat.add_mul,Nat.eq_zero_of_le_zero q,Nat.add_zero]

theorem Block.odds (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (v : Z) (hv : v ≠ o i) : sum3 (row L i k j v) % 2 = 1 := by
  have e : row L i k j v = fun w =>
      face L (pair i j) i k v w + face L (cube i j k) i k v w := by
    funext w; rw [P.face_row H ik jk off]
    exact face_add L (pair i j) (cube i j k) i k v w
  rw [e,show ∀ p q : Z → Nat, sum3 (fun w => p w + q w) = sum3 p + sum3 q from
    fun _ _ => by simp only [sum3]; omega]
  rw [face_sum L _ _ _ _ 0 (fun _ => pair_out ik jk P.ne),
      face_sum L _ _ _ _ 1 (fun _ => cube_third),P.degree H v hv]
  omega

theorem Block.column (P : Block L s i j) (H : Hub L s o) (ik : i ≠ k) (jk : j ≠ k)
    (off : Xij L j k = 0)
    (w : Z) : sum3 (fun v => row L i k j v w) % 2 = 0 := by
  have z (b : Box d) (e : layers i j k b ≠ 0) : wide b i = 1 := by
    unfold layers pair cube at e; split at e <;> split at e <;> omega
  simp only [P.face_row H ik jk off,face_flip L _ i k]
  rw [face_sum L _ _ _ _ 1 z]; omega

end Ternary.Sora
