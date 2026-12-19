import Ternary.MatchFour
import Ternary.OFinal

/-!
# The first higher-rank obstruction to a perfect matching

The three letters of a non-central cut have one anchored and two
off-centre sections.  At minimum rank-two expenditure the off-centre
sections force a gap in the possible number of non-central triples.
-/
namespace Ternary.Joint
open Lower Chart

private theorem D_eq {s j k l : Fin 4} (hf : Frame s j k l) (L : List (Box 4)) :
    D L s j = Xij L j k + Xij L j l := by
  have hjk := hf.2.2.2.1
  have hjl := hf.2.2.2.2.1
  unfold D Xij
  simp only [hjk,hjl,ite_false,← total_plus]
  apply congrArg (total L); funext x
  have hp := four_sum hf (fun i => isPair (axis x i))
  rw [sumI_pairs] at hp
  rw [hp]
  cases axis x s <;> cases axis x j <;> cases axis x k <;> cases axis x l <;> simp [isPair]

private theorem off {L : List (Box 4)} (h : Double L) (ha : C L 0 = 0)
    {s j : Fin 4} (hn : s ≠ j) (hj : Xi L j = 3) (hb : C L 1 = 3) (hc : C L 2 = 7) :
    D L s j = 0 ∨ (D L s j = 3 ∧ 4 ≤ E L s j) := by
  obtain ⟨k,l,hf⟩ := frame hn
  have hf' : Frame j s k l := by unfold Frame at *; grind
  rw [E,D_eq hf,D_eq hf']
  exact off_shape h ha hf hj hb hc

private theorem Y_eq (L : List (Box 5)) {i j : Fin 5} (hn : i ≠ j) {t : Fin 4}
    (hk : ∀ x : Box 5, axis (shrink x i) t = axis x j) (v : Fin 3) :
    Y L i j v = Xi (restrictList L i v) t := by
  unfold Y Xi
  rw [restrict_total]
  apply congrArg (total L); funext x
  simp only [hn,ite_false,hk,pairs_shrink x i]
  grind

def width2 (L : List (Box 5)) (i : Fin 5) := sum3 (fun v => C (restrictList L i v) 2)

variable {L : List (Box 5)} {s : Fin 5} {f : Fin 5 → Fin 5}

private theorem central_cost (h : Double L) (ha : C L 0 = 0)
    (hs : Xi L s = 3) (ho : ∀ i, i ≠ s → Xi L i = 0) (hm : Matching L s f) :
    24 ≤ width2 L s := by
  have zs := together L s (zero 4)
  simp only [zero_eq,freq_zero,freq_one,ha,hs,sum3] at zs
  have ze (v : Fin 3) : C (restrictList L s v) 0 ≤ 2 := by
    have := even (restrict_double h s v)
    rw [freq_zero] at this
    have := one_cut L s v
    omega
  have zz (v : Fin 3) : C (restrictList L s v) 0 = 2 := by
    have : v=0 ∨ v=1 ∨ v=2 := by omega
    have := ze 0
    have := ze 1
    have := ze 2
    rcases ‹v=0 ∨ v=1 ∨ v=2› with rfl|rfl|rfl <;> omega
  have hh (v : Fin 3) : 8 ≤ C (restrictList L s v) 2 := by
    apply center_low (restrict_double h s v) (zz v)
    rw [← sumY]
    have he : (fun k => Y L s k v) = fun _ => 0 := by
      funext k
      by_cases eq : s=k
      · subst k; simp [Y,total_const]
      · have := Y_cap L s k eq v
        rw [ho k (Ne.symm eq), hm.2.2] at this
        simp at this
        exact this
    rw [he,sumI_zero]
  have := hh 0
  have := hh 1
  have := hh 2
  simp only [width2,sum3]
  omega

private theorem distribute {a b c p q r : Nat}
    (t : a+b+c=3) (u : p+q+r=8)
    (a0 : a ≠ 1) (b0 : b ≠ 1) (c0 : c ≠ 1)
    (p0 : p ≠ 1) (q0 : q ≠ 1) (r0 : r ≠ 1)
    (x : (a+p)%2=1) (y : (b+q)%2=1) (z : (c+r)%2=1)
    (e : p ≤ 4) (g : q ≤ 4) (h : r ≤ 4) :
    ((a=3 ∧ p=2) ∨ (a=0 ∧ p=3)) ∧
    ((b=3 ∧ q=2) ∨ (b=0 ∧ q=3)) ∧
    ((c=3 ∧ r=2) ∨ (c=0 ∧ r=3)) := by omega

private def Tier (a b c e : Nat) : Prop :=
  (a=3 ∧ 4 ≤ b) ∨ (a=0 ∧ 7 ≤ b ∧ (b=7 → c=0 ∨ (c=3 ∧ 4 ≤ e)))

private theorem triple_cost {a p w b q x c r y e t z o : Nat}
    (u : a+p+w=3) (v : c+r+y=2*o)
    (c0 : c ≤ o) (r0 : r ≤ o) (y0 : y ≤ o)
    (_e0 : 2*(o+e)+4 ≤ b+q+x) (t0 : 2*(o+t)+4 ≤ b+q+x) (z0 : 2*(o+z)+4 ≤ b+q+x)
    (h : Tier a b c e) (i : Tier p q r t) (j : Tier w x y z) :
    18 ≤ b+q+x ∧ (b+q+x=18 → o=0 ∨ o=3 ∨ 5 ≤ o) := by
  rcases h with h|h <;> rcases i with i|i <;> rcases j with j|j <;> omega

theorem matched_cost (h : Double L) (ha : C L 0 = 0) (hc : C L 2 = 8)
    (hs : Xi L s = 3) (ho : ∀ i, i ≠ s → Xi L i = 0)
    (hm : Matching L s f) {i : Fin 5} (hi : i ≠ s) :
    18 ≤ width2 L i ∧
      (width2 L i = 18 → O L s i (f i)=0 ∨ O L s i (f i)=3 ∨ 5 ≤ O L s i (f i)) := by
  have ij : i ≠ f i := fun e => hi ((hm.2.1 i).mp e.symm)
  have js : f i ≠ s := by
    intro e
    have := hm.1 i
    rw [e,(hm.2.1 s).mpr rfl] at this
    exact hi this.symm
  obtain ⟨a,ea⟩ := keep i s hi
  obtain ⟨b,eb⟩ := keep i (f i) ij
  have sum (v : Fin 3) : C (restrictList L i v) 1 = Y L i s v + Y L i (f i) v := by
    rw [← sumY]
    have e : (fun k => Y L i k v) = fun k => Y L i s v*(if k=s then 1 else 0) +
        Y L i (f i) v*(if k=f i then 1 else 0) := by
      funext k
      by_cases ks : k=s
      · simp [ks,Ne.symm js]
      by_cases kj : k=f i
      · simp [kj,js]
      simp only [ks,kj,ite_false,Nat.mul_zero,Nat.add_zero]
      by_cases ik : i=k
      · subst k; simp [Y,total_const]
      have := Y_cap L i k ik v
      rw [ho k ks,hm.2.2] at this
      simpa [kj] using this
    rw [e,sumI_add,sumI_mul,sumI_delta,sumI_mul,sumI_delta,Nat.mul_one,Nat.mul_one]
  have odd (v : Fin 3) : (Y L i s v + Y L i (f i) v)%2=1 := by
    rw [← sum,← sumY]
    exact odd_row h ha i (ho i hi) v
  have cap4 (v : Fin 3) : Y L i (f i) v ≤ 4 := by
    have := Y_cap L i (f i) ij v
    simpa [ho (f i) js,hm.2.2,hi] using this
  have us := Y_sum L i s hi
  have uj := Y_sum L i (f i) ij
  simp [sum3,hs,ho (f i) js,hm.2.2,hi,Ne.symm js] at us uj
  have ne := Y_ne_one h ha i (ho i hi)
  have d := distribute us uj (ne s 0) (ne s 1) (ne s 2) (ne (f i) 0) (ne (f i) 1)
    (ne (f i) 2) (odd 0) (odd 1) (odd 2) (cap4 0) (cap4 1) (cap4 2)
  have on (v : Fin 3) : (Y L i s v = 3 ∧ Y L i (f i) v = 2) ∨
      (Y L i s v = 0 ∧ Y L i (f i) v = 3) := by
    have : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact d.1
    · exact d.2.1
    · exact d.2.2
  have tier (v : Fin 3) : Tier (Y L i s v) (C (restrictList L i v) 2)
      (D (restrictList L i v) a b) (E (restrictList L i v) a b) := by
    have h' := restrict_double h i v
    have z : C (restrictList L i v) 0=0 := by
      have := one_cut L i v
      have := ho i hi
      omega
    have sa := Y_eq L hi ea v
    have jb := Y_eq L ij eb v
    have an : a ≠ b := by
      intro eq
      rw [eq] at sa
      have := on v
      omega
    have := sum v
    rcases on v with ⟨ps,pj⟩|⟨ps,pj⟩
    · exact Or.inl ⟨ps,anchored h' z an (by omega) (by omega) (by omega)⟩
    · exact Or.inr ⟨ps,off_low h' z (by omega),off h' z an (by omega) (by omega)⟩
  obtain ⟨st,b1,b2⟩ := O_lift hm hc hi rfl ea eb
  exact triple_cost us st (b1 0) (b1 1) (b1 2) (b2 0) (b2 1) (b2 2)
    (tier 0) (tier 1) (tier 2)

private theorem volume3 (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hc : C L 2 = 8) : C L 3 % 2 = 0 := by
  let tail (x : Box 5) := if 4 ≤ pairs x then 2^(pairs x-4) else 0
  have hv := volume h
  have e (x : Box 5) : 2^pairs x = (if pairs x=0 then 1 else 0) +
      2*(if pairs x=1 then 1 else 0) + 4*(if pairs x=2 then 1 else 0) +
      8*(if pairs x=3 then 1 else 0) + 16*tail x := by
    have aux : ∀ k : Fin 6, 2^k.val = (if k.val=0 then 1 else 0) +
        2*(if k.val=1 then 1 else 0) + 4*(if k.val=2 then 1 else 0) +
        8*(if k.val=3 then 1 else 0) + 16*(if 4 ≤ k.val then 2^(k.val-4) else 0) := by
      decide +kernel
    exact aux ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩
  simp only [e,total_plus,total_scale] at hv
  unfold C at *
  omega

/-- The first three counts force a rank-three improvement independently
of the total size of the five-dimensional double cover. -/
theorem five_gap (h : Double L) (ha : C L 0 = 0) (hb : C L 1 = 3)
    (hc : C L 2 = 8) : 14 ≤ C L 3 := by
  obtain ⟨s,hs,ho,f,hm⟩ := matching h ha hb hc
  let bound (i : Fin 5) := 18 + 6*(if i=s then 1 else 0)
  have lb (i : Fin 5) : bound i ≤ width2 L i := by
    by_cases hi : i=s
    · subst i; simpa [bound] using central_cost h ha hs ho hm
    · simpa [bound,hi] using (matched_cost h ha hc hs ho hm hi).1
  have cost : sumI bound = 96 := by
    unfold bound
    rw [sumI_add,sumI_mul,sumI_delta]; rfl
  have total : sumI (width2 L) = 24 + 6*C L 3 := by
    have t := all_axes L 2
    rw [hc] at t
    exact t
  have low := sumI_mono lb
  have par := volume3 h ha hb hc
  apply Nat.le_of_not_gt; intro hg
  have eq : C L 3 = 12 := by omega
  have tight (i : Fin 5) : width2 L i = bound i := by
    have h' := sumI_mono (fun j => show
        bound j + (width2 L i - bound i)*(if j=i then 1 else 0) ≤ width2 L j by
      by_cases e : j=i
      · subst j; have := lb i; simp; omega
      · simpa [e] using lb j)
    rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at h'
    have := lb i
    omega
  have impossible := O_final hm (fun i hi =>
    (matched_cost h ha hc hs ho hm hi).2 (by rw [tight]; simp [bound,hi]))
  have center : width2 L s = 24 := by rw [tight]; simp [bound]
  have nt := N_eq hc hm
  unfold width2 at center
  omega

end Ternary.Joint
