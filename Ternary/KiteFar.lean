import Ternary.KiteFarGlobal
import Ternary.Jade

/-! The trimmed mask alternative requires many distinct full-word
conflict patterns among the retained masks, at every distance cutoff. -/
namespace Ternary.KiteFar
open Lower Chart SupportCode Beacon IrisDist JadeDist
open DawnMix JadeSlice Jade HaloClip
open Active.Refine.Foot.Offset.Carrier (dist)
open scoped Classical
set_option maxHeartbeats 2800000
variable {d : Nat} {b c : Box d} {L : List (Box d)}

private theorem emptyMeet (p : profile b c = SupportCode.empty d) (q : 0 < jointSize b c) :
    Touch b c := by
  induction d with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ d ih =>
    have side (s t : Side) (j : clash s t=false) (k : 0 < overlapSize s t) :
        ∃ i, s.hit i=1 ∧ t.hit i=1 := by
      revert j k
      cases s with
      | one i | omitOne i =>
        cases t with
        | one j | omitOne j => revert i j;decide
    rw [together] at q
    obtain ⟨i,a,m⟩ := side b.1 c.1 (congrArg Prod.fst p) (Nat.pos_of_mul_pos_right q)
    obtain ⟨x,u,v⟩ := ih (congrArg Prod.snd p) (Nat.pos_of_mul_pos_left q)
    exact ⟨(i,x),by simp [hit,a,u],by simp [hit,m,v]⟩

theorem nonempty (p : Safe L) (u : b ∈ L) (v : c ∈ L) {r : Nat} (k : 0 < band r b c) :
    profile b c ≠ SupportCode.empty d := by
  intro e
  unfold band at k
  split at k
  · next h =>
    have a := p.contact _ u _ v (emptyMeet e k)
    subst c;rw [self] at h;omega
  omega

theorem uniform (p : Safe L) (equal : ∀ b ∈ L, ∀ c ∈ L, support b = support c)
    (r : Nat) : 4*bandMass L r ≤ 3*(2^d*countSets L r) := by
  have t (b) (u : b ∈ L) (c) (v : c ∈ L) : band r b c ≤ same (buy L r b) b c := by
    by_cases h : 0 < band r b c
    · have i : buy L r b (profile b c) = 1 := ite_eq_left ⟨c,v,h,rfl⟩
      have n : b ≠ c := by
        intro a;subst c;unfold band at h;rw [self] at h;split at h <;> omega
      rw [same,ite_eq_left ⟨n,equal b u c v⟩,i,Nat.mul_one]
      unfold band;split <;> omega
    omega
  have x := total_le L _ _ (fun b u => Nat.le_trans (Nat.mul_le_mul_left 4
    (total_le L _ _ (fun c v => t b u c v))) (sameRow p b (buy L r b)))
  simp only [total_scale] at x
  exact x

variable {g : Nat} {A M W R N : List (Box (d+3))}

theorem retained (h : Tight A M) (t : Peel M W R N) : Safe W := by
  have u := t.perm.nodup_iff.mp (List.nodup_append.mp (unique h.1)).2.1
  apply safe h (List.nodup_append.mp (List.nodup_append.mp u).1).1
  exact fun _ m => t.perm.mem_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl m))))

noncomputable def bound (L : List (Box d)) (r : Nat) :=
  12*(2^d*L.length) + 11*(2^d*countSets L r) + 12*(rate d r*L.length^2)

theorem upper (h : Tight A M) (t : Peel M W R N) (r : Nat) :
    12*overlapMass W [] ≤ bound W r := by
  have := t.farBound h
  have := farUpper (retained h t) r
  unfold bound
  omega

theorem transfer (lo : Floor (d+2)) (h : Tight A M)
    (e : A.length+M.length+g=8*2^d) (dp : 0 < d) (t : Peel M W R N)
    {v : Fin d → Fin 3 → Nat} (valid : Valid A M v) (u z k r : Nat) (p : 0 < k)
    (b : d*(z+R.length)+2*u*A.length ≤ 3*d*g+2*savings v+d*A.length)
    (a : W.length ≤ (4*k+1)*z) :
    9*(A.length+M.length)^2+9*g*2^d+2*2^u*A.length ≤ 9*(overlapMass A M+g*g) ∨
    (z ≤ W.length ∧ 6*((256*k+1)^(d/(4*k+1))*W.length^2) ≤
      (256*k)^(d/(4*k+1))*bound W r) := by
  rcases Jade.transfer lo h.1.1 e dp t valid u z k p b a with f|⟨l,q⟩
  · exact Or.inl f
  right
  refine ⟨l,Nat.le_trans (Nat.mul_le_mul_left 6 q) ?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (upper h t r))
  rw [show (12:Nat)=6*2 by rfl]
  exact Nat.le_of_eq (by ac_rfl)

end Ternary.KiteFar
