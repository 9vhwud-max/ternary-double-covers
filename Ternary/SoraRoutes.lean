import Ternary.SoraUnmatched

/-! Two-cut parity when a missing edge receives no unmatched projection. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}
variable {o : Fin d → Z} {b : Box d}

def Silent (L : List (Box d)) (i k : Fin d) :=
  ∀ j, Loose L i j k → ¬ Active L i j k

theorem Silent.rev (z : Silent L i k) : Silent L k i :=
  fun j q e => z j q.rev e.rev

theorem Loose.face_row (U : Loose L i j k) (H : Hub L s o)
    (v w : Z) (r : j=s → v ≠ o i) :
    row L i k j v w = face L (cube i j k) i k v w := by
  apply same; intro b hb
  rw [ite_eq_right (show ¬(j=i ∨ j=k) from fun a => a.elim U.ij.symm U.jk)]
  have x : ¬ (pairs b = 2 ∧ wide b j = 1 ∧ wide b k = 1) :=
    fun a => forbid U.jk U.c hb a.1 a.2.1 a.2.2
  have y : ¬ (pairs b = 2 ∧ wide b i = 1 ∧ wide b j = 1) :=
    fun a => forbid U.ij U.a hb a.1 a.2.1 a.2.2
  by_cases a : pairs b = 1
  · by_cases t : j=s
    · subst j
      simp [a,cube,H.fixed hb a U.ij U.a v, r rfl]
    · simp [a,cube,H.thin hb a t]
  have := wide_bit b i; have := wide_bit b k
  rcases wide_bit b j with p|p
  · simp [cube,p]
  · have q : cube i j k b = if pairs b = wide b i + wide b k + 1 then 1 else 0 := by
      unfold cube; split <;> split <;> omega
    rw [q,p]; split <;> simp

theorem Silent.clear (z : Silent L i k) (H : Hub L s o) (ik : i ≠ k)
    (q : Xij L i k = 0) (v w : Z) (hv : v ≠ o i) (j : Fin d)
    (a : Xij L i j = 0) (c : Xij L k j = 0) : row L i k j v w % 2 = 0 := by
  by_cases r : j=i ∨ j=k
  · rw [row_self L i k j v w r]
  have U : Loose L i j k := ⟨fun e => r (.inl e.symm),ik,fun e => r (.inr e),
    a,q,(Xij_symm L _ _).trans c⟩
  rw [U.face_row H v w (fun _ => hv)]
  have h : face L (cube i j k) i k v w % 2 ≠ 1 := fun e => z j U ⟨v,w,e⟩
  omega

theorem sum_residue (p : Fin d → Nat) :
    sumI p % 2 = sumI (fun j => p j % 2) % 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [sumI,sumI]
    have := ih (fun i => p i.succ)
    omega

theorem Block.center_hot (P : Block L s i j) (H : Hub L s o) (z : Silent L i s)
    (t : ∀ k, Xij L s k = 0) : Hot L o i j s := by
  obtain ⟨v,_,hv,_,_⟩ := other (o i)
  refine ⟨v,hv,?_⟩; intro w
  have r := row_odd H.double P.left v w
    (H.point_free P.left P.left P.sep v w (fun _ => hv))
  rw [sum_residue] at r
  have q : (fun k => if k=j then 0 else row L i s k v w % 2) = fun _ => 0 := by
    funext k; split
    · rfl
    · next h => exact z.clear H P.left P.sep v w hv k (P.out k h) (t k)
  have h := without (fun k => row L i s k v w % 2) j
  rw [q,sumI_zero] at h; omega

theorem Block.sibling_full (P : Block L s i j) (Q : Block L s k j) (H : Hub L s o)
    (ik : i ≠ k) (z : Silent L i k) (v : Z) (hv : v ≠ o i) : Full L i j k v := by
  intro w
  have a := P.out k Q.ne
  have r := row_odd H.double ik v w (H.point_free ik P.left a v w (fun _ => hv))
  rw [sum_residue] at r
  have q : (fun l => if l=j then 0 else row L i k l v w % 2) = fun _ => 0 := by
    funext l; split
    · rfl
    · next h => exact z.clear H ik a v w hv l (P.out l h) (Q.out l h)
  have h := without (fun l => row L i k l v w % 2) j
  rw [q,sumI_zero] at h; omega

theorem Block.relay (P : Block L s i j) (Q : Block L s k l) (H : Hub L s o)
    (ik : i ≠ k) (jk : j ≠ k) (jl : j ≠ l) (z : Silent L i k)
    (v w : Z) (hv : v ≠ o i) : (row L i k j v w + row L k i l w v) % 2 = 1 := by
  have a := P.out k jk.symm
  have r := row_odd H.double ik v w (H.point_free ik P.left a v w (fun _ => hv))
  have t (m : Fin d) (mj : m ≠ j) (ml : m ≠ l) : row L i k m v w % 2 = 0 :=
    z.clear H ik a v w hv m (P.out m mj) (Q.out m ml)
  rw [sum_residue,two_terms jl t] at r
  rw [row_symm L k i]; omega

end Ternary.Sora
