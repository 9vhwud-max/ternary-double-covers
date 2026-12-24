import Ternary.SoraSupport

/-! The omission marginals forced by an isolated block. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

theorem Hub.pair_face (H : Hub L s o) (_ij : i ≠ j) (a : i ≠ s)
    (c : j ≠ s) (v u : Z) :
    points L i j v u = face L (pair i j) i j v u := by
  apply same; intro b hb
  have := H.positive hb
  have := wide_bit b i; have := wide_bit b j
  have := H.thin hb (i := i) (u := a)
  have := H.thin hb (i := j) (u := c)
  unfold pair
  split <;> split <;> first | omega | simp

theorem Hub.point_free (H : Hub L s o) (ik : i ≠ k) (a : i ≠ s)
    (q : Xij L i k = 0) (v w : Z) (r : k=s → v ≠ o i) :
    points L i k v w = 0 := by
  apply vanish; intro b hb
  have := H.positive hb
  have := wide_bit b i; have := wide_bit b k
  have := H.thin hb (i := i) (u := a)
  split
  · have e : pairs b = 1 := by
      by_cases t : pairs b = 1
      · exact t
      · exact (forbid ik q hb (by omega) (by omega) (by omega)).elim
    by_cases t : k=s
    · subst k; rw [H.fixed hb e a q,ite_eq_right (r rfl),Nat.zero_mul]
    · have := H.thin hb e t; omega
  · rfl

theorem Hub.Y_pair (H : Hub L s o) (ij : i ≠ j) (c : j ≠ s) (v : Z) :
    Y L i j v = freqAt L (pair i j) i v := by
  apply same; intro b hb
  change (if i=j then 0 else if pairs b = wide b i + 1 then
    touch b i v * wide b j else 0) = pair i j b * touch b i v
  rw [ite_eq_right ij]
  have := H.thin hb (i := j) (u := c)
  rcases wide_bit b i with p|p <;> rcases wide_bit b j with q|q <;>
    simp [pair,p,q] <;> grind


theorem Block.odd (P : Block L s i j) (H : Hub L s o) (v : Z) (hv : v ≠ o i) :
    freqAt L (pair i j) i v % 2 = 1 := by
  rw [← H.Y_pair P.ne P.right]
  have t := odd_row H.double H.noPoints i (H.rest i P.left) v
  have z (k : Fin d) (kj : k ≠ j) (ks : k ≠ s) : Y L i k v = 0 := by
    by_cases e : i=k
    · simp [Y,e,total_const]
    · have q := Y_cap L i k e v
      rw [H.rest k ks,P.out k kj] at q; omega
  rw [two_terms P.right z,H.anchor i P.left P.sep,ite_eq_right hv,Nat.add_zero] at t
  exact t

theorem Block.all_omissions (P : Block L s i j) (H : Hub L s o) (u : Z) :
    1 ≤ absent L (pair i j) j u := by
  obtain ⟨v,_,hv,_,_⟩ := other (o i)
  have e := point_even H.double P.ne v u
  rw [H.pair_face P.ne P.left P.right] at e
  have q := split_total L (fun b => pair i j b * touch b i v) j u
  change face L (pair i j) i j v u + _ = freqAt L (pair i j) i v at q
  have z : absent L (fun b => pair i j b * touch b i v) j u ≤ absent L (pair i j) j u := by
    apply total_le; intro b _
    rw [Nat.mul_right_comm]
    rcases hit_bit b i v with a|a <;> simp [a]
  have := P.odd H v hv; omega

theorem Block.degree (P : Block L s i j) (H : Hub L s o) (v : Z) (hv : v ≠ o i) :
    freqAt L (pair i j) i v = 3 := by
  have m : freqAt L (pair i j) i v ≠ 1 := by
    rw [← H.Y_pair P.ne P.right]
    exact Y_ne_one H.double H.noPoints i (H.rest i P.left) j v
  have t := split_total L (pair i j) i v
  rw [pair_total L P.ne] at t
  have := P.cap; have := P.odd H v hv
  by_cases a : Xij L i j = 5
  · have r := (P.flip a).all_omissions H v
    rw [pair_flip j i] at r; omega
  · omega

theorem Block.pair_missing (P : Block L s i j) :
    sum3 (absent L (pair i j) j) = Xij L i j := by
  rw [absent_sum L (pair i j) j,pair_total L P.ne]
  intro b e; unfold pair at e; split at e <;> omega

theorem Block.singleton (P : Block L s i j) (H : Hub L s o) (a : Xij L i j = 5) :
    absent L (pair i j) j (o j) = 1 := by
  obtain ⟨v,w,hv,hw,vw⟩ := other (o j)
  have p (u : Z) (hu : u ≠ o j) : absent L (pair i j) j u = 2 := by
    have t := split_total L (pair j i) j u
    rw [(P.flip a).degree H u hu,pair_flip j i,pair_total L P.ne] at t; omega
  have q := P.pair_missing
  rw [perm3 _ hv hw vw,p v hv,p w hw] at q; omega

theorem Block.one_per_stripe (P : Block L s i j) (H : Hub L s o) (v : Z) (hv : v ≠ o i)
    (u : Z) : total L (fun b => pair i j b * touch b i v * miss b j u) = 1 := by
  let p := fun b => pair i j b * touch b i v
  have a : total L p = 3 := P.degree H v hv
  have z (w : Z) : 1 ≤ absent L p j w := by
    have e := point_even H.double P.ne v w
    rw [H.pair_face P.ne P.left P.right] at e
    change freqAt L p j w % 2 = 0 at e
    have := split_total L p j w; omega
  have e : sum3 (absent L p j) = 3 := by
    rw [absent_sum L p j,a]
    intro b hb
    unfold p pair at hb; split at hb <;> first | omega | simp at hb
  change absent L p j u = 1
  obtain ⟨b,c,hb,hc,h⟩ := other u
  rw [perm3 _ hb hc h] at e
  have := z u; have := z b; have := z c; omega

end Ternary.Sora
