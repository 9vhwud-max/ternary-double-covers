import Ternary.JuncoLoss

/-! The smaller alternate class loses exactly one occurrence at every small-colour cut. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem equilibrium {u v : Nat} (n : 4 ≤ I.length) (m : 2 ≤ u)
    (ord : u ≤ v) (s : u+v = 2*I.length)
    {B C : Nat → Nat} (e : total I B ≤ u) (f : total I C ≤ v)
    (w : ∀ k ∈ I, B k + C k = 2)
    (rule : ∀ k ∈ I, u ≤ B k + 1 ∨ u + 1 = B k + I.length) :
    u = I.length ∧ v = I.length := by
  have both : total I B + total I C = 2*I.length := by
    rw [←total_plus, total_eq (g:=fun _ => 2) w,total_const]
  have exactB : total I B = u := by omega
  by_cases lo : u+1 < I.length
  · have bad := total_le I (fun _ => 1) B (fun k hk => by
      have := rule k hk;omega)
    rw [total_const,Nat.one_mul] at bad
    omega
  by_cases high : u = I.length
  · omega
  have p (k) (hk : k ∈ I) : B k = 0 ∨ (I.length = 4 ∧ B k = 2) := by
    have := rule k hk;have := w k hk;omega
  have even : total I B = 2*total I (fun k => B k / 2) := by
    rw [←total_scale]
    apply total_eq;intro k hk;have := p k hk;omega
  by_cases z : I.length = 4
  · omega
  have zero : total I B = total I (fun _ => 0) :=
    total_eq fun k hk => (p k hk).resolve_right (fun r => z r.1)
  rw [total_const,Nat.zero_mul] at zero;omega

structure Frame (I : Ax) (L : Fam) (j : Nat) (a : Z) (z : W) : Prop where
  h : Valid I L
  d : I.Nodup
  hj : j ∈ I
  n : 4 ≤ (I.erase j).length
  g : Children I L
  gc : ∀ k ∈ I, ∀ v, Children (I.erase k) (cut L k v)
  norm : Normal (I.erase j) (cut L j a)
  cen : Centres (I.erase j) (cut L j a) z
  wide : ∀ u, 2 ≤ size L j u

variable {z : W}

theorem Frame.core (r : Frame I L j a z) (hk : k ∈ I.erase j) :
    Normal ((I.erase k).erase j) (cut (cut L k (z k)) j a) ∧
      Centres ((I.erase k).erase j) (cut (cut L k (z k)) j a) z := by
  rw [List.erase_comm,cut_comm]
  exact r.cen.inherit r.norm (r.h.slice r.d r.hj a) (r.d.erase _) r.n
    (r.gc j r.hj a) hk

theorem Frame.alternate (r : Frame I L j a z) (hk : k ∈ I.erase j)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ub : 2 ≤ size (cut L k (z k)) j b) (uc : 2 ≤ size (cut L k (z k)) j c) :
    Normal (I.erase k) (cut L k (z k)) ∧ size (cut L k (z k)) j a = 2 ∧
      size (cut L k (z k)) j b + 1 = (I.erase j).length ∧
      size (cut L k (z k)) j c + 1 = (I.erase j).length := by
  have ki := List.mem_of_mem_erase hk
  have jk := erase_in (erase_ne r.d hk).symm r.hj
  have nk := List.length_erase_of_mem ki
  have nj := List.length_erase_of_mem r.hj
  have n := r.n
  have core := (r.core hk).1
  have s := rejoin (r.g k ki _) (r.h.slice r.d ki (z k)) (r.d.erase k) jk
    (.inl core) bc ub uc
  have e := core.2.1
  rw [List.length_erase_of_mem jk] at e
  have f := len_cut (cut L k (z k)) j a
  rcases s with good|bad
  · have sz := good.2.1
    have t : size (cut L k (z k)) j a = 2 := by omega
    have := good.unique (by omega) jk t ab.symm
    have := good.unique (by omega) jk t ac.symm
    exact ⟨good,t,by omega,by omega⟩
  · have dim := bad.1
    have sz := bad.2.1
    have := atMostTen r.h r.d (by omega)
    have := r.norm.2.1
    have := len_cut L j a
    have := size_mono L j k a (z k)
    omega

end Ternary.Junco
